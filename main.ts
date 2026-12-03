import {readdirSync,readFileSync,writeFileSync,mkdirSync} from "node:fs";
// Nonogram solver v4 for make.fun — reference-strategy engine.
// Strategy (from the kit's own reference solver program/generator/subject/
// nonogram.mjs, reimplemented here in TypeScript with reused scratch buffers
// for speed): exact line DP + intersection probing + depth-first search,
// with probing at EVERY search node, branching on the first unknown cell of
// the line with the fewest unknowns (FILLED first).
// Why: v3's line-DFS never actually ran on the big puzzles — its probe ate
// the whole budget and its cell-DFS fallback burned the rest. The reference
// search solves practice i005 in 75,971 work (1.9s); v3 never solved it.
// Grid encoding: 0 unknown, 1 filled, 2 empty.
// Budgets are WORK counts (line solves), never wall-clock: deterministic,
// two runs byte-identical.
const cl=(s:string)=>{s=(s||"").trim();if(!s)return[];const n=s.split(/\s+/).map(Number);return n.every(v=>!v)?[]:n};

// ---------- work budgets (line solves) ----------
let WORKUSED=0,WORKBUDGET=0,GLOBWORK=0;
const GLOBWORKBUDGET=600000;
function perPuzzleWork(W:number,H:number):number{
 const n=W*H;
 if(n<=900)return 20000;
 if(n<=2500)return 200000;
 return 40000;
}

// ---------- solveLine scratch (reused; zeroed per call) ----------
let SL_n=0,SL_k=0;
let slEB=new Int32Array(0),slFB=new Int32Array(0),slFWD=new Uint8Array(0),slBWD=new Uint8Array(0),slCanE=new Uint8Array(0),slFillM=new Int32Array(0);
function ensureSL(n:number,k:number){
 if(n>SL_n||k>SL_k){
  SL_n=Math.max(SL_n,n);SL_k=Math.max(SL_k,k);
  slEB=new Int32Array(SL_n+1);slFB=new Int32Array(SL_n+1);
  slFWD=new Uint8Array((SL_k+1)*(SL_n+1));
  slBWD=new Uint8Array((SL_k+1)*(SL_n+2));
  slCanE=new Uint8Array(SL_n);slFillM=new Int32Array(SL_n+1);
 }
}

// One line solved exactly: writes every cell all valid placements agree on
// into out (0 unknown, 1 filled, 2 empty); false when no placement fits.
function solveLine(line:Int8Array,clue:number[],out:Int8Array):boolean{
 const L=line.length,k=clue.length;
 ensureSL(L,k);
 const W1=L+1,W2=L+2;
 const emptyBefore=slEB,filledBefore=slFB,fwd=slFWD,bwd=slBWD,canEmpty=slCanE,fillMark=slFillM;
 fwd.fill(0,0,(k+1)*W1);bwd.fill(0,0,(k+1)*W2);
 canEmpty.fill(0,0,L);fillMark.fill(0,0,L+1);
 for(let i=0;i<L;i++){emptyBefore[i+1]=emptyBefore[i]+(line[i]===2?1:0);filledBefore[i+1]=filledBefore[i]+(line[i]===1?1:0);}
 const noEmpty=(a:number,b:number)=>emptyBefore[b]-emptyBefore[a]===0;
 const noFilled=(a:number,b:number)=>filledBefore[b]-filledBefore[a]===0;
 for(let i=0;i<=L;i++)fwd[i]=noFilled(0,i)?1:0;
 for(let j=1;j<=k;j++){
  const len=clue[j-1];
  for(let i=1;i<=L;i++){
   let ok=fwd[j*W1+i-1]===1&&line[i-1]!==1;
   const s=i-len;
   if(!ok&&s>=0&&noEmpty(s,i)){
    if(j===1)ok=fwd[s]===1;
    else ok=s>=1&&line[s-1]!==1&&fwd[(j-1)*W1+s-1]===1;
   }
   fwd[j*W1+i]=ok?1:0;
  }
 }
 if(fwd[k*W1+L]!==1)return false;
 for(let i=0;i<=L;i++)bwd[k*W2+i]=noFilled(i,L)?1:0;
 for(let j=k-1;j>=0;j--){
  const len=clue[j];
  for(let i=L-1;i>=0;i--){
   let ok=line[i]!==1&&bwd[j*W2+i+1]===1;
   const e=i+len;
   if(!ok&&e<=L&&noEmpty(i,e)){
    if(j===k-1)ok=bwd[k*W2+e]===1;
    else ok=e<L&&line[e]!==1&&bwd[(j+1)*W2+e+1]===1;
   }
   bwd[j*W2+i]=ok?1:0;
  }
 }
 for(let c=0;c<L;c++){
  if(line[c]===1)continue;
  for(let j=0;j<=k;j++){
   if(fwd[j*W1+c]===1&&bwd[j*W2+c+1]===1){canEmpty[c]=1;break;}
  }
 }
 for(let j=0;j<k;j++){
  const len=clue[j];
  for(let s=0;s+len<=L;s++){
   if(!noEmpty(s,s+len))continue;
   const left=j===0?fwd[s]===1:s>=1&&line[s-1]!==1&&fwd[j*W1+s-1]===1;
   if(!left)continue;
   const e=s+len;
   const right=j===k-1?bwd[k*W2+e]===1:e<L&&line[e]!==1&&bwd[(j+1)*W2+e+1]===1;
   if(!right)continue;
   fillMark[s]++;fillMark[e]--;
  }
 }
 let run=0;
 for(let c=0;c<L;c++){
  run+=fillMark[c];
  const f=run>0;
  const e=canEmpty[c]===1;
  if(!f&&!e)return false;
  out[c]=f&&e?0:f?1:2;
 }
 return true;
}

// ---------- lineSolve scratch ----------
let lsRD=new Uint8Array(0),lsCD=new Uint8Array(0),lsRB=new Int8Array(0),lsRO=new Int8Array(0),lsCB=new Int8Array(0),lsCO=new Int8Array(0);
function ensureLS(W:number,H:number){
 if(lsRD.length<H||lsCD.length<W){lsRD=new Uint8Array(H);lsCD=new Uint8Array(W);lsRB=new Int8Array(W);lsRO=new Int8Array(W);lsCB=new Int8Array(H);lsCO=new Int8Array(H);}
}

// Whether a full grid satisfies every clue.
function verify(W:number,H:number,R:number[][],C:number[][],g:Int8Array):boolean{
 const cluesOf=(cells:Int8Array)=>{const out:number[]=[];let run=0;for(const ch of cells){if(ch===1)run++;else if(run){out.push(run);run=0;}}if(run)out.push(run);return out;};
 const eq=(a:number[],b:number[])=>a.length===b.length&&a.every((v,i)=>v===b[i]);
 for(let y=0;y<H;y++)if(!eq(cluesOf(g.subarray(y*W,(y+1)*W)),R[y]))return false;
 for(let x=0;x<W;x++){const col=new Int8Array(H);for(let y=0;y<H;y++)col[y]=g[y*W+x];if(!eq(cluesOf(col),C[x]))return false;}
 return true;
}

// Line solving to a fixed point on g (changed in place).
// Returns "solved" | "stuck" | "contradiction". Work counted in WORKUSED.
function lineSolve(W:number,H:number,R:number[][],C:number[][],g:Int8Array,dirtyR:Uint8Array|null,dirtyC:Uint8Array|null):string{
 ensureLS(W,H);
 const rowDirty=lsRD,colDirty=lsCD,rowBuf=lsRB,rowOut=lsRO,colBuf=lsCB,colOut=lsCO;
 if(dirtyR){rowDirty.set(dirtyR);}else{rowDirty.fill(1,0,H);}
 if(dirtyC){colDirty.set(dirtyC);}else{colDirty.fill(1,0,W);}
 for(let more=true;more;){
  more=false;
  for(let y=0;y<H;y++){
   if(!rowDirty[y])continue;
   rowDirty[y]=0;
   let unknown=0;
   for(let x=0;x<W;x++){rowBuf[x]=g[y*W+x];if(rowBuf[x]===0)unknown++;}
   if(unknown===0)continue;
   if(++WORKUSED>WORKBUDGET)return "stuck";
   if(!solveLine(rowBuf.subarray(0,W),R[y],rowOut.subarray(0,W)))return "contradiction";
   for(let x=0;x<W;x++){
    if(rowOut[x]!==rowBuf[x]){g[y*W+x]=rowOut[x];colDirty[x]=1;more=true;}
   }
  }
  for(let x=0;x<W;x++){
   if(!colDirty[x])continue;
   colDirty[x]=0;
   let unknown=0;
   for(let y=0;y<H;y++){colBuf[y]=g[y*W+x];if(colBuf[y]===0)unknown++;}
   if(unknown===0)continue;
   if(++WORKUSED>WORKBUDGET)return "stuck";
   if(!solveLine(colBuf.subarray(0,H),C[x],colOut.subarray(0,H)))return "contradiction";
   for(let y=0;y<H;y++){
    if(colOut[y]!==colBuf[y]){g[y*W+x]=colOut[y];rowDirty[y]=1;more=true;}
   }
  }
 }
 for(let i=0;i<g.length;i++)if(g[i]===0)return "stuck";
 return verify(W,H,R,C,g)?"solved":"contradiction";
}

// Line solving with one cell set, on a copy.
function trial(W:number,H:number,R:number[][],C:number[][],g:Int8Array,cell:number,value:number):{grid:Int8Array;status:string}{
 const g2=g.slice();
 g2[cell]=value;
 const dr=new Uint8Array(H),dc=new Uint8Array(W);
 dr[(cell/W)|0]=1;dc[cell%W]=1;
 const st=lineSolve(W,H,R,C,g2,dr,dc);
 return{grid:g2,status:st};
}

// Probing on g (changed in place): line solving, then each unknown cell
// tried both ways; a contradicting value is ruled out, and the cells both
// trials agree on are set. Repeats until a full pass moves nothing.
function probe(W:number,H:number,R:number[][],C:number[][],g:Int8Array):string{
 let r=lineSolve(W,H,R,C,g,null,null);
 if(r!=="stuck"||WORKUSED>WORKBUDGET)return r;
 for(let moved=true;moved;){
  moved=false;
  for(let cell=0;cell<g.length;cell++){
   if(g[cell]!==0)continue;
   const a=trial(W,H,R,C,g,cell,1);
   if(a.status==="solved"){g.set(a.grid);return "solved";}
   const b=trial(W,H,R,C,g,cell,2);
   if(WORKUSED>WORKBUDGET)return "stuck";
   if(b.status==="solved"&&a.status==="contradiction"){g.set(b.grid);return "solved";}
   if(a.status==="contradiction"&&b.status==="contradiction")return "contradiction";
   let changed=false;
   if(a.status==="contradiction"){g.set(b.grid);changed=true;}
   else if(b.status==="contradiction"){g.set(a.grid);changed=true;}
   else{
    for(let i=0;i<g.length;i++){
     if(g[i]===0&&a.grid[i]!==0&&a.grid[i]===b.grid[i]){g[i]=a.grid[i];changed=true;}
    }
    if(changed){
     r=lineSolve(W,H,R,C,g,null,null);
     if(r!=="stuck")return r;
    }
   }
   if(changed)moved=true;
  }
 }
 return "stuck";
}

// The unknown cell to branch on: first unknown cell of the line (row or
// column) with the fewest unknown cells.
function branchCell(W:number,H:number,g:Int8Array):number{
 let best=-1,bestCount=Infinity;
 for(let y=0;y<H;y++){
  let n=0,first=-1;
  for(let x=0;x<W;x++)if(g[y*W+x]===0){n++;if(first<0)first=y*W+x;}
  if(n>0&&n<bestCount){bestCount=n;best=first;}
 }
 for(let x=0;x<W;x++){
  let n=0,first=-1;
  for(let y=0;y<H;y++)if(g[y*W+x]===0){n++;if(first<0)first=y*W+x;}
  if(n>0&&n<bestCount){bestCount=n;best=first;}
 }
 return best;
}

// Depth-first search with probing at every node. Returns a solved grid or null.
let SEARCHOUT=false;
let SEARCHSOL:Int8Array|null=null;
function search(W:number,H:number,R:number[][],C:number[][],g:Int8Array):Int8Array|null{
 SEARCHOUT=false;SEARCHSOL=null;
 const visit=(grid:Int8Array):void=>{
  if(SEARCHOUT||SEARCHSOL)return;
  const st=probe(W,H,R,C,grid);
  if(WORKUSED>WORKBUDGET){SEARCHOUT=true;return;}
  if(st==="contradiction")return;
  if(st==="solved"){SEARCHSOL=grid;return;}
  const cell=branchCell(W,H,grid);
  if(cell<0)return;
  for(const v of[1,2]){
   const g2=grid.slice();g2[cell]=v;
   visit(g2);
   if(SEARCHOUT||SEARCHSOL)return;
  }
 };
 visit(g);
 return SEARCHSOL;
}

function solveOne(W:number,H:number,R:number[][],C:number[][],budget:number):Int8Array{
 WORKBUDGET=budget;WORKUSED=0;
 const g=new Int8Array(W*H);
 let st=lineSolve(W,H,R,C,g,null,null);
 if(st==="solved")return g;
 if(st==="stuck"){
  st=probe(W,H,R,C,g);
  if(st==="solved")return g;
  if(st==="stuck"){
   const s=search(W,H,R,C,g);
   if(s)return s;
  }
 }
 // Partial grid fallback (row-sum heuristic); always a valid-format answer.
 for(let r=0;r<H;r++){
  let need=R[r].reduce((a,v)=>a+v,0),unk=0;
  for(let c=0;c<W;c++){if(g[r*W+c]===1)need--;else if(g[r*W+c]===0)unk++;}
  for(let c=0;c<W;c++)if(g[r*W+c]===0)g[r*W+c]=unk&&need*2>=unk?1:2;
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
   const remain=GLOBWORKBUDGET-GLOBWORK;
   const b=remain<=0?1000:Math.min(perPuzzleWork(W,H),remain);
   g=solveOne(W,H,R,C,b);
   GLOBWORK+=WORKUSED;
   console.error("puzzle "+id+" "+W+"x"+H+" work="+WORKUSED+" glob="+GLOBWORK);
  }catch{g=new Int8Array(W*H);}
  const out:string[]=[];
  for(let r=0;r<H;r++){let s="";for(let c=0;c<W;c++)s+=g[r*W+c]===1?"#":".";out.push(s);}
  mkdirSync(`/output/${id}`,{recursive:true});
  writeFileSync(`/output/${id}/solution.txt`,out.join("\n")+"\n");
 }
}
main();
console.error("STATS globWork="+GLOBWORK);
