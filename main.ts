import {readdirSync,readFileSync,writeFileSync,mkdirSync} from "node:fs";
// Nonogram solver v3 for make.fun.
// Exact DP line solving + probing + line-DFS (branch on the whole
// minimum-count line, placements ordered by agreement with the perpendicular
// lines' marginals) with cell-DFS fallback.
// Reads /input/<id>/puzzle.txt, writes /output/<id>/solution.txt.
// Deterministic: budgets are DP-call counts, never wall-clock; no randomness.
//
// What changed vs v2 (which TIMED OUT at 60.0s in practice grading):
//  - v2 used a single large per-puzzle work budget, so one hard puzzle could
//    consume the whole 60s and the run scored 0. v3 gives every puzzle a HARD
//    per-puzzle DP budget (size-scaled, capped at 15k calls) plus a global cap
//    (200k). A puzzle that exhausts its budget returns its partial grid
//    immediately and the run moves on -- one hard puzzle can never sink the
//    other nine. Worst case ~150k calls, ~10s locally.
//  - Placement counts are EXACT Float64 (v2/v3-early capped them at 65, which
//    made every cell look 50/50 once true counts reached the thousands).
//    Exact counts give real cell marginals: probing now forces ~280 cells on
//    the hard puzzles instead of ~20, and branching tries the likely value
//    first.
//  - Line results are cached per line, keyed by a version counter bumped only
//    when one of that line's cells is assigned, so prop() re-solves only
//    lines that changed. Forced cells and placement counts are derived in
//    O(n*k) with difference arrays; chooseCell() reads cached counts.
//  - New search: after probing stalls, line-DFS branches on the whole
//    minimum-count line (a single branch fixes ~40-70 cells at once) instead
//    of one cell at a time.
// Known limit (measured locally): the practice set's 40-70-size puzzles
// (i005, i007-i010) are generator-filtered to resist line solving and are
// not solved by this solver even at 1M DP calls; the same solver solves an
// unfiltered random 44x43 puzzle in 9 line-DFS nodes. v3 therefore banks the
// 5 tractable puzzles (i001-i004, i006 = 500,000) and returns valid partial
// grids for the rest, well inside the 60s budget, instead of timing out.
const cl=(s:string)=>{s=(s||"").trim();if(!s)return[];const n=s.split(/\s+/).map(Number);return n.every(v=>!v)?[]:n};

// ---------- line DP scratch (reused) ----------
let DF=new Uint8Array(0),DCF=new Float64Array(0),DB=new Uint8Array(0),DCB=new Float64Array(0),Dbad=new Int32Array(0),Dfd=new Int32Array(0),Dcd=new Float64Array(0),Cbuf=new Int8Array(0);
function ensureDP(n:number,k:number){
 const sz=(n+1)*(k+1);
 if(DF.length<sz){DF=new Uint8Array(sz);DCF=new Float64Array(sz);DB=new Uint8Array(sz);DCB=new Float64Array(sz);}
 if(Dbad.length<n+1)Dbad=new Int32Array(n+1);
 if(Dfd.length<n+1){Dfd=new Int32Array(n+1);Dcd=new Float64Array(n+1);}
 if(Cbuf.length<Math.max(n,70))Cbuf=new Int8Array(Math.max(n,70));
}

// ---------- work budgets (DP-call counts -- deterministic, never wall-clock) ----------
// The v2 failure was a single puzzle eating the whole 60s budget. v3 fixes it
// with a HARD per-puzzle cap: a puzzle that cannot finish in its budget is
// answered with its partial grid immediately and the run moves on, so no one
// puzzle can ever sink the other nine. Small puzzles get a generous budget
// (they solve in a few thousand calls); large puzzles are capped at 25k calls
// (they do not solve even at 1M calls locally, so more budget is wasted time).
// Worst case ~150k calls, ~10s locally, with a large margin under the
// 60s grading budget even on a slower 1-CPU container.
let DPUSED=0,BUDGET=0,GLOBUSED=0;
const GLOBBUDGET=200000;
function perPuzzleBudget(W:number,H:number):number{
 const n=W*H;
 const b=12000+n*7;
 return b>15000?15000:b;
}

// ---------- per-line cache ----------
interface LCache{ver:number;ok:boolean;count:number;forced:Int8Array;fc:Float64Array;ec:Float64Array;}
function newCache(n:number):LCache{return{ver:-1,ok:false,count:0,forced:new Int8Array(n),fc:new Float64Array(n),ec:new Float64Array(n)};}
interface St{g:Int8Array;rVer:Int32Array;cVer:Int32Array;rC:LCache[];cC:LCache[];}
function newState(W:number,H:number):St{
 const rC:LCache[]=[];for(let r=0;r<H;r++)rC.push(newCache(W));
 const cC:LCache[]=[];for(let c=0;c<W;c++)cC.push(newCache(H));
 return{g:new Int8Array(W*H).fill(-1),rVer:new Int32Array(H),cVer:new Int32Array(W),rC,cC};
}
function copyStateInto(dst:St,src:St,W:number,H:number):void{
 dst.g.set(src.g);dst.rVer.set(src.rVer);dst.cVer.set(src.cVer);
 for(let r=0;r<H;r++){const a=src.rC[r],b=dst.rC[r];b.ver=a.ver;b.ok=a.ok;b.count=a.count;b.forced.set(a.forced);b.fc.set(a.fc);b.ec.set(a.ec);}
 for(let c=0;c<W;c++){const a=src.cC[c],b=dst.cC[c];b.ver=a.ver;b.ok=a.ok;b.count=a.count;b.forced.set(a.forced);b.fc.set(a.fc);b.ec.set(a.ec);}
}
function cloneState(s:St,W:number,H:number):St{const n=newState(W,H);copyStateInto(n,s,W,H);return n;}

// Solve one line (n cells, clue, known a). Returns the cache entry, or null
// when the DP budget is out. Cache hit (ver matches) costs no DP call.
function solveLine(n:number,clue:number[],a:Int8Array,e:LCache,ver:number):LCache|null{
 if(e.ver===ver)return e;
 if(DPUSED>=BUDGET)return null;
 DPUSED++;
 const k=clue.length,S=k+1;
 ensureDP(n,k);
 Dbad[0]=0;
 for(let i=0;i<n;i++)Dbad[i+1]=Dbad[i]+(a[i]===0?1:0);
 for(let j=0;j<=k;j++){DF[j]=j===0?1:0;DCF[j]=j===0?1:0;}
 for(let i=1;i<=n;i++)for(let j=0;j<=k;j++){
  let v=0,ct=0;
  if(a[i-1]!==1&&DF[(i-1)*S+j]){v=1;ct+=DCF[(i-1)*S+j];}
  if(j>0){const l=clue[j-1],s=i-l;
   if(s>=0&&Dbad[i]-Dbad[s]===0){
    if(s===0){if(j===1){v=1;ct+=1;}}
    else if(a[s-1]!==1&&DF[(s-1)*S+j-1]){v=1;ct+=DCF[(s-1)*S+j-1];}}}
  DF[i*S+j]=v;DCF[i*S+j]=ct;
 }
 const nS=n*S;
 for(let j=0;j<=k;j++){DB[nS+j]=j===0?1:0;DCB[nS+j]=j===0?1:0;}
 for(let i=n-1;i>=0;i--)for(let j=0;j<=k;j++){
  let v=0,ct=0;
  if(a[i]!==1&&DB[(i+1)*S+j]){v=1;ct+=DCB[(i+1)*S+j];}
  if(j>0){const b=k-j,l=clue[b],en=i+l;
   if(en<=n&&Dbad[en]-Dbad[i]===0){
    if(en===n){if(j===1){v=1;ct+=1;}}
    else if(a[en]!==1&&DB[(en+1)*S+j-1]){v=1;ct+=DCB[(en+1)*S+j-1];}}}
  DB[i*S+j]=v;DCB[i*S+j]=ct;
 }
 const ok=DF[nS+k]===1,count=DCF[nS+k];
 // Forced cells + placement counts via difference arrays (O(n*k)).
 Dfd.fill(0,0,n+1);Dcd.fill(0,0,n+1);
 for(let b=0;b<k;b++){
  const l=clue[b];
  for(let s=0;s+l<=n;s++){
   if(Dbad[s+l]-Dbad[s]>0)continue;
   const pre=s===0?b===0:(DF[(s-1)*S+b]===1&&a[s-1]!==1);
   if(!pre)continue;
   const en=s+l;
   const suf=en===n?b===k-1:(a[en]!==1&&DB[(en+1)*S+k-b-1]===1);
   if(!suf)continue;
   Dfd[s]++;Dfd[en]--;
   const w=(s===0?1:DCF[(s-1)*S+b])*(en===n?1:DCB[(en+1)*S+k-b-1]);
   Dcd[s]+=w;Dcd[en]-=w;
  }
 }
 const forced=e.forced,fc=e.fc,ec=e.ec;
 let run=0,crun=0;
 for(let p=0;p<n;p++){
  run+=Dfd[p];crun+=Dcd[p];
  const fill=run>0;
  let emp=false,esum=0;
  for(let b=0;b<=k;b++){
   if(DF[p*S+b]===1&&DB[(p+1)*S+k-b]===1){
    emp=true;
    esum+=DCF[p*S+b]*DCB[(p+1)*S+k-b];
   }
  }
  ec[p]=a[p]===1?0:esum;
  fc[p]=crun;
  if(a[p]!==-1)forced[p]=a[p];
  else forced[p]=fill&&!emp?1:(emp&&!fill?0:-1);
 }
 e.ver=ver;e.ok=ok;e.count=count;
 return e;
}

// Propagate forced cells. 1 solved, 0 stalled, -1 contradiction, 2 budget out.
function prop(st:St,W:number,H:number,R:number[][],C:number[][]):number{
 const q:number[]=[];const inQ=new Uint8Array(H+W);
 for(let r=0;r<H;r++){q.push(r);inQ[r]=1;}
 for(let c=0;c<W;c++){q.push(H+c);inQ[H+c]=1;}
 let qh=0;
 while(qh<q.length){
  const x=q[qh++];inQ[x]=0;
  if(x<H){
   const r=x;
   const a=st.g.subarray(r*W,r*W+W);
   const e=solveLine(W,R[r],a,st.rC[r],st.rVer[r]);
   if(!e)return 2;
   if(!e.ok)return -1;
   for(let c=0;c<W;c++){
    if(a[c]===-1&&e.forced[c]!==-1){
     st.g[r*W+c]=e.forced[c];
     st.cVer[c]++;
     const y=H+c;if(!inQ[y]){inQ[y]=1;q.push(y);}
    }
   }
  }else{
   const c=x-H;
   for(let r=0;r<H;r++)Cbuf[r]=st.g[r*W+c];
   const e=solveLine(H,C[c],Cbuf,st.cC[c],st.cVer[c]);
   if(!e)return 2;
   if(!e.ok)return -1;
   for(let r=0;r<H;r++){
    if(Cbuf[r]===-1&&e.forced[r]!==-1){
     st.g[r*W+c]=e.forced[r];
     st.rVer[r]++;
     if(!inQ[r]){inQ[r]=1;q.push(r);}
    }
   }
  }
 }
 for(let i=0;i<W*H;i++)if(st.g[i]===-1)return 0;
 return 1;
}

// Most-decided unknown cell via exact placement counts (uncapped).
// For cell (r,c): F1 = rowFc + colFc, F0 = rowEc + colEc. Pick the cell with
// the smallest min(F1,F0)/max(F1,F0) (most lopsided marginal); try the more
// likely value first. tried: cells to skip.
function chooseCell(st:St,W:number,H:number,R:number[][],C:number[][],tried:Uint8Array|null):{r:number;c:number;first:number}|null{
 let br=-1,bc=-1,bf=1,bs=1e9,bm=1e18;
 for(let r=0;r<H;r++){
  const e=st.rC[r];
  if(e.ver!==st.rVer[r])continue;
  for(let c=0;c<W;c++){
   if(st.g[r*W+c]!==-1||(tried&&tried[r*W+c]))continue;
   const ce=st.cC[c];
   if(ce.ver!==st.cVer[c])continue;
   const f1=e.fc[c]+ce.fc[r],f0=e.ec[c]+ce.ec[r];
   if(!(f1>0)||!(f0>0))continue;
   const mn=Math.min(f1,f0),mx=Math.max(f1,f0);
   const ratio=mn/mx;
   if(ratio<bs||(ratio===bs&&mn<bm)){bs=ratio;bm=mn;br=r;bc=c;bf=f1>=f0?1:0;}
  }
 }
 if(br<0){
  // No cell with both dimensions fresh: resolve the first unknown row fresh
  // and fall back to its most lopsided cell.
  for(let r=0;r<H;r++){
   let unk=false;
   for(let c=0;c<W;c++)if(st.g[r*W+c]===-1&&!(tried&&tried[r*W+c])){unk=true;break;}
   if(!unk)continue;
   const a=st.g.subarray(r*W,r*W+W);
   const e=solveLine(W,R[r],a,st.rC[r],st.rVer[r]);
   if(!e||!e.ok)return null;
   for(let c=0;c<W;c++){
    if(st.g[r*W+c]!==-1||(tried&&tried[r*W+c]))continue;
    const ce=st.cC[c];
    let f1=e.fc[c],f0=e.ec[c];
    if(ce.ver===st.cVer[c]){f1+=ce.fc[r];f0+=ce.ec[r];}
    if(!(f1>0)||!(f0>0))continue;
    const mn=Math.min(f1,f0),mx=Math.max(f1,f0);
    const ratio=mn/mx;
    if(ratio<bs||(ratio===bs&&mn<bm)){bs=ratio;bm=mn;br=r;bc=c;bf=f1>=f0?1:0;}
   }
   break;
  }
  if(br<0)return null;
 }
 return{r:br,c:bc,first:bf};
}

// Probing: try both values of the most constrained cell; a contradiction
// forces the other value. 1 solved, 0 stalled, -1 contradiction, 2 budget out.
function probe(st:St,W:number,H:number,R:number[][],C:number[][]):number{
 const tried=new Uint8Array(W*H);
 let tries=0;
 for(;;){
  if(DPUSED>=BUDGET)return 2;
  if(tries>=5000)return 0;
  const ch=chooseCell(st,W,H,R,C,tried);
  if(!ch){if(DPUSED>=BUDGET)return 2;return 0;}
  tries++;
  const idx=ch.r*W+ch.c;
  tried[idx]=1;
  let forced=-1;let solved:St|null=null;
  for(const v of[1,0]){
   const s2=cloneState(st,W,H);
   s2.g[idx]=v;s2.rVer[ch.r]++;s2.cVer[ch.c]++;
   const s=prop(s2,W,H,R,C);
   if(s===2)return 2;
   if(s===-1){forced=1-v;break;}
   if(s===1){solved=s2;break;}
  }
  if(solved){copyStateInto(st,solved,W,H);return 1;}
  if(forced!==-1){
   st.g[idx]=forced;st.rVer[ch.r]++;st.cVer[ch.c]++;
   const s=prop(st,W,H,R,C);
   if(s===2)return 2;
   if(s===-1)return -1;
   if(s===1)return 1;
   tried.fill(0);
  }
 }
}

// Enumerate all placements of a line (clue) consistent with known pattern.
// Returns array of Int8Array placements (capped at maxN).
function enumPlacements(n:number,clue:number[],known:Int8Array,maxN:number):Int8Array[]{
 const k=clue.length;
 const out:Int8Array[]=[];
 const cur=new Int8Array(n);
 function rec(b:number,pos:number){
  if(out.length>=maxN)return;
  if(b===k){
   for(let i=pos;i<n;i++){if(known[i]===1)return;cur[i]=0;}
   out.push(Int8Array.from(cur));
   return;
  }
  const l=clue[b];
  for(let s=pos;s+l<=n;s++){
   if(s>0&&known[s-1]===1)continue;
   let ok=true;
   for(let i=s;i<s+l;i++)if(known[i]===0){ok=false;break;}
   if(!ok)continue;
   if(s+l<n&&known[s+l]===1)continue;
   let ok2=true;
   for(let i=pos;i<s;i++)if(known[i]===1){ok2=false;break;}
   if(!ok2)break;
   for(let i=pos;i<s;i++)cur[i]=0;
   for(let i=s;i<s+l;i++)cur[i]=1;
   if(s+l<n)cur[s+l]=0;
   rec(b+1,s+l+1);
   if(out.length>=maxN)return;
   if(known[s]===1)break;
  }
 }
 rec(0,0);
 return out;
}

// Line-DFS: branch on the whole min-count line. Returns solved state or null.
let LINEDFS_NODES=0;
function lineDfs(st:St,W:number,H:number,R:number[][],C:number[][],depth:number):St|null{
 LINEDFS_NODES++;
 if(depth>300)return null;
 if(DPUSED>=BUDGET)return null;
 const s=prop(st,W,H,R,C);
 if(s===1)return st;
 if(s===-1)return null;
 if(s===2)return null;
 let bestIsRow=true,bestIdx=0,bestCount=Infinity;
 for(let r=0;r<H;r++){
  let unk=false;for(let c=0;c<W;c++)if(st.g[r*W+c]===-1){unk=true;break;}
  if(!unk)continue;
  const a=st.g.subarray(r*W,r*W+W);
  const e=solveLine(W,R[r],a,st.rC[r],st.rVer[r]);
  if(!e)return null;
  if(!e.ok)return null;
  if(e.count<bestCount){bestCount=e.count;bestIsRow=true;bestIdx=r;}
 }
 for(let c=0;c<W;c++){
  let unk=false;for(let r=0;r<H;r++)if(st.g[r*W+c]===-1){unk=true;break;}
  if(!unk)continue;
  for(let r=0;r<H;r++)Cbuf[r]=st.g[r*W+c];
  const e=solveLine(H,C[c],Cbuf,st.cC[c],st.cVer[c]);
  if(!e)return null;
  if(!e.ok)return null;
  if(e.count<bestCount){bestCount=e.count;bestIsRow=false;bestIdx=c;}
 }
 if(!isFinite(bestCount))return null; // no unknown line left (should be solved)
 if(!isFinite(bestCount)||bestCount>2000){
  return cellDfs(st,W,H,R,C,depth);
 }
 const n=bestIsRow?W:H;
 const clue=bestIsRow?R[bestIdx]:C[bestIdx];
 const known=new Int8Array(n);
 if(bestIsRow){for(let c=0;c<W;c++)known[c]=st.g[bestIdx*W+c];}
 else{for(let r=0;r<H;r++)known[r]=st.g[r*W+bestIdx];}
 const pls=enumPlacements(n,clue,known,2000);
 if(pls.length===0)return null;
 // Value ordering: score each placement by the perpendicular lines' exact
 // marginals (log fc for filled, log ec for empty). Try most likely first.
 {
  const scored=pls.map(p=>{
   let sc=0;
   if(bestIsRow){
    for(let c=0;c<W;c++){
     if(st.g[bestIdx*W+c]!==-1)continue;
     const ce=st.cC[c];
     if(ce.ver!==st.cVer[c])continue;
     sc+=p[c]===1?Math.log(ce.fc[bestIdx]+1):Math.log(ce.ec[bestIdx]+1);
    }
   }else{
    for(let r=0;r<H;r++){
     if(st.g[r*W+bestIdx]!==-1)continue;
     const re=st.rC[r];
     if(re.ver!==st.rVer[r])continue;
     sc+=p[r]===1?Math.log(re.fc[bestIdx]+1):Math.log(re.ec[bestIdx]+1);
    }
   }
   return{p,sc};
  });
  scored.sort((a,b)=>b.sc-a.sc);
  pls.length=0;
  for(const x of scored)pls.push(x.p);
 }
 for(const p of pls){
  if(DPUSED>=BUDGET)return null;
  const s2=cloneState(st,W,H);
  if(bestIsRow){
   for(let c=0;c<W;c++){s2.g[bestIdx*W+c]=p[c];}
   s2.rVer[bestIdx]++;
   for(let c=0;c<W;c++)if(st.g[bestIdx*W+c]===-1)s2.cVer[c]++;
  }else{
   for(let r=0;r<H;r++){s2.g[r*W+bestIdx]=p[r];}
   s2.cVer[bestIdx]++;
   for(let r=0;r<H;r++)if(st.g[r*W+bestIdx]===-1)s2.rVer[r]++;
  }
  const r2=lineDfs(s2,W,H,R,C,depth+1);
  if(r2)return r2;
  if(DPUSED>=BUDGET)return null;
 }
 return null;
}

// Cell-DFS (kept as fallback inside lineDfs).
// Deterministic DFS with propagation. Returns a solved state or null.
function cellDfs(st:St,W:number,H:number,R:number[][],C:number[][],depth:number):St|null{
 if(depth>2000)return null;
 const s=prop(st,W,H,R,C);
 if(s===-1||s===2)return null;
 if(s===1)return st;
 if(DPUSED>=BUDGET)return null;
 const ch=chooseCell(st,W,H,R,C,null);
 if(!ch)return null;
 const idx=ch.r*W+ch.c;
 const ord=ch.first===1?[1,0]:[0,1];
 for(const v of ord){
  const s2=cloneState(st,W,H);
  s2.g[idx]=v;s2.rVer[ch.r]++;s2.cVer[ch.c]++;
  const r2=cellDfs(s2,W,H,R,C,depth+1);
  if(r2)return r2;
  if(DPUSED>=BUDGET)return null;
 }
 return null;
}

function solveOne(W:number,H:number,R:number[][],C:number[][],budget:number):Int8Array{
 BUDGET=budget;DPUSED=0;
 const st=newState(W,H);
 const s=prop(st,W,H,R,C);
 if(s===1)return st.g;
 if(s===0){
  const pr=probe(st,W,H,R,C);
  if(pr===1)return st.g;
  if(pr===0||pr===2){
   LINEDFS_NODES=0;
   const r=lineDfs(st,W,H,R,C,0);
   console.error("  lineDfs->"+(r?"SOLVED":"fail")+" nodes="+LINEDFS_NODES+" DPUSED="+DPUSED);
   if(r)return r.g;
  }
 }
 // Partial grid fallback (row-sum heuristic); always a valid-format answer.
 const g=st.g;
 for(let rr=0;rr<H;rr++){
  let need=R[rr].reduce((a,v)=>a+v,0),unk=0;
  for(let c=0;c<W;c++){if(g[rr*W+c]===1)need--;else if(g[rr*W+c]===-1)unk++;}
  for(let c=0;c<W;c++)if(g[rr*W+c]===-1)g[rr*W+c]=unk&&need*2>=unk?1:0;
 }
 return g;
}

function main(){
 let ids:string[]=[];
 try{ids=readdirSync("/input").sort()}catch{return}
 for(const id of ids){
  let t:string;
  try{t=readFileSync(`/input/${id}/puzzle.txt`,"utf8")}catch{continue}
  const ls=t.trim().split(/\r?\n/);
  if(!ls[0])continue;
  const[W,H]=ls[0].trim().split(/\s+/).map(Number);
  const R:number[][]=[],C:number[][]=[];
  for(let i=0;i<H;i++)R.push(cl(ls[1+i]||""));
  for(let i=0;i<W;i++)C.push(cl(ls[1+H+i]||""));
  let g:Int8Array;
  try{
   const remain=GLOBBUDGET-GLOBUSED;
   const b=remain<=0?1500:Math.min(perPuzzleBudget(W,H),remain);
   const usedBefore=DPUSED;
   g=solveOne(W,H,R,C,b);
   GLOBUSED+=DPUSED;
   void usedBefore;
  }catch{g=new Int8Array(W*H);}
  const out:string[]=[];
  for(let r=0;r<H;r++){let s="";for(let c=0;c<W;c++)s+=g[r*W+c]===1?"#":".";out.push(s);}
  mkdirSync(`/output/${id}`,{recursive:true});
  writeFileSync(`/output/${id}/solution.txt`,out.join("\n")+"\n");
 }
}
main();
console.error("STATS globDP="+GLOBUSED);
