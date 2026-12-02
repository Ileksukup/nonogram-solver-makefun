import {readdirSync,readFileSync,writeFileSync,mkdirSync} from "node:fs";
// Nonogram solver v2 for make.fun: exact DP line solving (flat reused buffers) + probing + DFS.
// Reads /input/<id>/puzzle.txt, writes /output/<id>/solution.txt (# filled, . empty).
// Deterministic: no clock, no randomness; every limit is a work count.
const cl=(s:string)=>{s=(s||"").trim();if(!s)return[];const n=s.split(/\s+/).map(Number);return n.every(v=>!v)?[]:n};
// Scratch buffers, reused by every line() call (no allocation in the hot path).
let SF=new Uint8Array(0),SB=new Uint8Array(0),SCF=new Uint8Array(0),SCB=new Uint8Array(0),Sbad=new Int32Array(0),Sfil=new Uint8Array(0),Semp=new Uint8Array(0),Sfc=new Uint8Array(0),Sec=new Uint8Array(0),Sforced=new Int8Array(0),Rbuf=new Int8Array(0),Cbuf=new Int8Array(0),QB=new Int32Array(0),IQ=new Uint8Array(0);
let WORK=0,WLIMIT=0;
function ensure(n:number,k:number){
 const sz=(n+1)*(k+1);
 if(SF.length<sz){SF=new Uint8Array(sz);SB=new Uint8Array(sz);SCF=new Uint8Array(sz);SCB=new Uint8Array(sz)}
 if(Sbad.length<n+1)Sbad=new Int32Array(n+1);
 if(Sfil.length<n){Sfil=new Uint8Array(n);Semp=new Uint8Array(n);Sfc=new Uint8Array(n);Sec=new Uint8Array(n);Sforced=new Int8Array(n)}
}
// Solve one line: n cells, clue c, known a (-1 unknown, 0 empty, 1 filled).
// need: also compute per-cell placement counts (fc/ec, capped at 65).
// Returned arrays are scratch: valid only until the next line() call.
function line(n:number,c:number[],a:Int8Array,need:boolean){
 const k=c.length,S=k+1;
 ensure(n,k);
 Sbad[0]=0;
 for(let i=0;i<n;i++)Sbad[i+1]=Sbad[i]+(a[i]===0?1:0);
 for(let j=0;j<=k;j++){SF[j]=j===0?1:0;SCF[j]=j===0?1:0}
 for(let i=1;i<=n;i++)for(let j=0;j<=k;j++){
  let v=0,ct=0;
  if(a[i-1]!==1&&SF[(i-1)*S+j]){v=1;ct+=SCF[(i-1)*S+j]}
  if(j>0){const l=c[j-1],s=i-l;
   if(s>=0&&Sbad[i]-Sbad[s]===0){
    if(s===0){if(j===1){v=1;ct+=1}}
    else if(a[s-1]!==1&&SF[(s-1)*S+j-1]){v=1;ct+=SCF[(s-1)*S+j-1]}}}
  SF[i*S+j]=v;SCF[i*S+j]=ct>65?65:ct;
 }
 const nS=n*S;
 for(let j=0;j<=k;j++){SB[nS+j]=j===0?1:0;if(need)SCB[nS+j]=j===0?1:0}
 for(let i=n-1;i>=0;i--)for(let j=0;j<=k;j++){
  let v=0,ct=0;
  if(a[i]!==1&&SB[(i+1)*S+j]){v=1;if(need)ct+=SCB[(i+1)*S+j]}
  if(j>0){const b=k-j,l=c[b],e=i+l;
   if(e<=n&&Sbad[e]-Sbad[i]===0){
    if(e===n){if(j===1){v=1;if(need)ct+=1}}
    else if(a[e]!==1&&SB[(e+1)*S+j-1]){v=1;if(need)ct+=SCB[(e+1)*S+j-1]}}}
  SB[i*S+j]=v;if(need)SCB[i*S+j]=ct>65?65:ct;
 }
 const ok=SF[nS+k]===1,count=SCF[nS+k];
 Sfil.fill(0,0,n);Semp.fill(0,0,n);
 if(need){Sfc.fill(0,0,n);Sec.fill(0,0,n)}
 for(let b=0;b<k;b++){const l=c[b];
  for(let s=0;s+l<=n;s++){
   if(Sbad[s+l]-Sbad[s]>0)continue;
   const pre=s===0?b===0:(SF[(s-1)*S+b]&&a[s-1]!==1);
   if(!pre)continue;
   const e=s+l;
   const suf=e===n?b===k-1:(a[e]!==1&&SB[(e+1)*S+k-b-1]);
   if(!suf)continue;
   for(let t=s;t<e;t++)Sfil[t]=1;
   if(need){const w=Math.min(65,(s===0?1:SCF[(s-1)*S+b])*(e===n?1:SCB[(e+1)*S+k-b-1]));for(let t=s;t<e;t++){const nv=Sfc[t]+w;Sfc[t]=nv>65?65:nv}}
  }}
 for(let p=0;p<n;p++){
  if(a[p]===1)continue;
  for(let b=0;b<=k;b++)if(SF[p*S+b]&&SB[(p+1)*S+k-b]){
   Semp[p]=1;
   if(need){const w=Math.min(65,SCF[p*S+b]*SCB[(p+1)*S+k-b]);const nv=Sec[p]+w;Sec[p]=nv>65?65:nv}else break;
  }
 }
 for(let p=0;p<n;p++){
  if(a[p]!==-1){Sforced[p]=a[p];continue}
  Sforced[p]=Sfil[p]&&!Semp[p]?1:Semp[p]&&!Sfil[p]?0:-1;
 }
 return{forced:Sforced,ok,count,fc:Sfc,ec:Sec};
}
// Propagate forced cells. 1 solved, 0 stalled, -1 contradiction, 2 work budget out.
function prop(g:Int8Array,W:number,H:number,R:number[][],C:number[][]):number{
 WORK++;
 if(WORK>WLIMIT)return 2;
 if(Rbuf.length<W)Rbuf=new Int8Array(W);
 if(Cbuf.length<H)Cbuf=new Int8Array(H);
 const cap=W*H+H+W;
 if(QB.length<cap)QB=new Int32Array(cap);
 if(IQ.length<H+W)IQ=new Uint8Array(H+W);
 let qh=0,qt=0;
 for(let r=0;r<H;r++){QB[qt++]=r;IQ[r]=1}
 for(let c=0;c<W;c++){QB[qt++]=H+c;IQ[H+c]=1}
 while(qh<qt){
  const x=QB[qh++];IQ[x]=0;
  if(x<H){
   const r=x;
   for(let c=0;c<W;c++)Rbuf[c]=g[r*W+c];
   const L=line(W,R[r],Rbuf,false);
   if(!L.ok){IQ.fill(0);return -1}
   for(let c=0;c<W;c++)if(Rbuf[c]===-1&&L.forced[c]!==-1){g[r*W+c]=L.forced[c];const y=H+c;if(!IQ[y]){IQ[y]=1;QB[qt++]=y}}
  }else{
   const c=x-H;
   for(let r=0;r<H;r++)Cbuf[r]=g[r*W+c];
   const L=line(H,C[c],Cbuf,false);
   if(!L.ok){IQ.fill(0);return -1}
   for(let r=0;r<H;r++)if(Cbuf[r]===-1&&L.forced[r]!==-1){g[r*W+c]=L.forced[r];if(!IQ[r]){IQ[r]=1;QB[qt++]=r}}
  }
 }
 for(let i=0;i<W*H;i++)if(g[i]===-1)return 0;
 return 1;
}
// Most constrained unknown cell (smallest rowCount*colCount); first = value with fewer placements.
// tried: cells to skip (or null). Returns null when nothing to branch on.
function chooseCell(g:Int8Array,W:number,H:number,R:number[][],C:number[][],tried:Uint8Array|null){
 WORK+=2;
 if(WORK>WLIMIT)return null;
 let br=-1,bc=1e9;
 for(let r=0;r<H;r++){
  let unk=false;
  for(let c=0;c<W;c++){Rbuf[c]=g[r*W+c];if(Rbuf[c]===-1&&!(tried&&tried[r*W+c]))unk=true}
  if(!unk)continue;
  const L=line(W,R[r],Rbuf,false);
  if(!L.ok)return null;
  if(L.count<bc){bc=L.count;br=r}
 }
 if(br<0)return null;
 let cc=-1,cm=1e9;
 for(let c=0;c<W;c++){
  if(g[br*W+c]!==-1||(tried&&tried[br*W+c]))continue;
  for(let r=0;r<H;r++)Cbuf[r]=g[r*W+c];
  const L=line(H,C[c],Cbuf,false);
  if(!L.ok)return null;
  if(L.count<cm){cm=L.count;cc=c}
 }
 if(cc<0)return null;
 for(let c=0;c<W;c++)Rbuf[c]=g[br*W+c];
 const Lr=line(W,R[br],Rbuf,true);
 const r1=Lr.fc[cc],r0=Lr.ec[cc];
 for(let r=0;r<H;r++)Cbuf[r]=g[r*W+cc];
 const Lc=line(H,C[cc],Cbuf,true);
 const c1=Lc.fc[br],c0=Lc.ec[br];
 return{r:br,c:cc,first:(r1+c1)<=(r0+c0)?1:0};
}
// Probing: try both values of the most constrained cell; a contradiction forces the other value.
// 1 solved, 0 stalled, -1 contradiction, 2 work budget out.
function probe(g:Int8Array,W:number,H:number,R:number[][],C:number[][]):number{
 const tried=new Uint8Array(W*H);
 for(;;){
  if(WORK>=WLIMIT)return 2;
  const ch=chooseCell(g,W,H,R,C,tried);
  if(!ch){if(WORK>=WLIMIT)return 2;return 0}
  const idx=ch.r*W+ch.c;
  tried[idx]=1;
  let forced=-1,solved:Int8Array|null=null;
  for(const v of[1,0]){
   const g2=g.slice();g2[idx]=v;
   const s=prop(g2,W,H,R,C);
   if(s===2)return 2;
   if(s===-1){forced=1-v;break}
   if(s===1){solved=g2;break}
  }
  if(solved){g.set(solved);return 1}
  if(forced!==-1){
   g[idx]=forced;
   const s=prop(g,W,H,R,C);
   if(s===2)return 2;
   if(s===-1)return -1;
   if(s===1)return 1;
   tried.fill(0);
  }
 }
}
// Deterministic DFS with propagation. Returns a solved grid or null.
function dfs(g:Int8Array,W:number,H:number,R:number[][],C:number[][],depth:number):Int8Array|null{
 if(depth>500)return null;
 const s=prop(g,W,H,R,C);
 if(s===-1||s===2)return null;
 if(s===1)return g;
 if(WORK>=WLIMIT)return null;
 const ch=chooseCell(g,W,H,R,C,null);
 if(!ch)return null;
 const idx=ch.r*W+ch.c;
 const ord=ch.first===1?[1,0]:[0,1];
 for(const v of ord){
  const g2=g.slice();g2[idx]=v;
  const r2=dfs(g2,W,H,R,C,depth+1);
  if(r2)return r2;
  if(WORK>=WLIMIT)return null;
 }
 return null;
}
function solveOne(W:number,H:number,R:number[][],C:number[][]){
 WORK=0;WLIMIT=200+((W*H)>>1);
 const g=new Int8Array(W*H).fill(-1);
 const s=prop(g,W,H,R,C);
 if(s===1)return g;
 if(s!==-1&&s!==2){
  const pr=probe(g,W,H,R,C);
  if(pr===1)return g;
  if(pr===0){
   const r=dfs(g,W,H,R,C,0);
   if(r)return r;
  }
 }
 for(let rr=0;rr<H;rr++){
  let need=R[rr].reduce((a,v)=>a+v,0),unk=0;
  for(let c=0;c<W;c++){if(g[rr*W+c]===1)need--;else if(g[rr*W+c]===-1)unk++}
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
  try{g=solveOne(W,H,R,C)}catch{g=new Int8Array(W*H)}
  const out:string[]=[];
  for(let r=0;r<H;r++){let s="";for(let c=0;c<W;c++)s+=g[r*W+c]===1?"#":".";out.push(s)}
  mkdirSync(`/output/${id}`,{recursive:true});
  writeFileSync(`/output/${id}/solution.txt`,out.join("\n")+"\n");
 }
}
main();
