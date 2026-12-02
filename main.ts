import {readdirSync,readFileSync,writeFileSync,mkdirSync} from "node:fs";
// Nonogram solver for make.fun: exact DP line solving + deterministic backtracking.
// Reads /input/<id>/puzzle.txt, writes /output/<id>/solution.txt (# filled, . empty).
const cl=(s:string)=>{s=(s||"").trim();if(!s)return[];const n=s.split(/\s+/).map(Number);return n.every(v=>!v)?[]:n};
// Solve one line: n cells, clue c, known a (-1 unknown, 0 empty, 1 filled).
// Returns forced cells, consistency, and placement count (capped at 65).
function line(n:number,c:number[],a:Int8Array){
 const k=c.length,bad=new Int32Array(n+1);
 for(let i=0;i<n;i++)bad[i+1]=bad[i]+(a[i]===0?1:0);
 const F:Array<Uint8Array>=Array.from({length:n+1},()=>new Uint8Array(k+1));
 const B:Array<Uint8Array>=Array.from({length:n+1},()=>new Uint8Array(k+1));
 const CF:Array<Uint8Array>=Array.from({length:n+1},()=>new Uint8Array(k+1));
 F[0][0]=1;CF[0][0]=1;B[n][0]=1;
 for(let i=1;i<=n;i++)for(let j=0;j<=k;j++){
  let v=0,ct=0;
  if(a[i-1]!==1&&F[i-1][j]){v=1;ct+=CF[i-1][j]}
  if(j>0){const l=c[j-1],s=i-l;
   if(s>=0&&bad[i]-bad[s]===0){
    if(s===0){if(j===1){v=1;ct+=1}}
    else if(a[s-1]!==1&&F[s-1][j-1]){v=1;ct+=CF[s-1][j-1]}}}
  F[i][j]=v;CF[i][j]=ct>65?65:ct;
 }
 for(let i=n-1;i>=0;i--)for(let j=0;j<=k;j++){
  let v=0;
  if(a[i]!==1&&B[i+1][j])v=1;
  if(j>0){const b=k-j,l=c[b],e=i+l;
   if(e<=n&&bad[e]-bad[i]===0){
    if(e===n){if(j===1)v=1}
    else if(a[e]!==1&&B[e+1][j-1])v=1}}
  B[i][j]=v;
 }
 const ok=!!F[n][k],count=CF[n][k];
 const fill=new Uint8Array(n),emp=new Uint8Array(n),forced=new Int8Array(n);
 for(let b=0;b<k;b++){const l=c[b];
  for(let s=0;s+l<=n;s++){
   if(bad[s+l]-bad[s]>0)continue;
   if(!(s===0?b===0:(F[s-1][b]&&a[s-1]!==1)))continue;
   const e=s+l;
   if(!(e===n?b===k-1:(a[e]!==1&&B[e+1][k-b-1])))continue;
   for(let t=s;t<e;t++)fill[t]=1;
  }}
 for(let p=0;p<n;p++){
  if(a[p]===1)continue;
  for(let b=0;b<=k;b++)if(F[p][b]&&B[p+1][k-b]){emp[p]=1;break}
 }
 for(let p=0;p<n;p++){
  if(a[p]!==-1){forced[p]=a[p];continue}
  forced[p]=fill[p]&&!emp[p]?1:emp[p]&&!fill[p]?0:-1;
 }
 return{forced,ok,count};
}
// Propagate forced cells across rows/columns until fixpoint. 1 solved, 0 stalled, -1 contradiction.
function prop(g:Int8Array,W:number,H:number,R:number[][],C:number[][]):number{
 const q:number[]=[],inQ=new Uint8Array(H+W);
 for(let r=0;r<H;r++){q.push(r);inQ[r]=1}
 for(let c=0;c<W;c++){q.push(H+c);inQ[H+c]=1}
 for(let h=0;h<q.length;h++){
  const x=q[h];inQ[x]=0;
  if(x<H){
   const r=x,a=new Int8Array(W);
   for(let c=0;c<W;c++)a[c]=g[r*W+c];
   const L=line(W,R[r],a);
   if(!L.ok)return -1;
   for(let c=0;c<W;c++)if(a[c]===-1&&L.forced[c]!==-1){g[r*W+c]=L.forced[c];const y=H+c;if(!inQ[y]){inQ[y]=1;q.push(y)}}
  }else{
   const c=x-H,a=new Int8Array(H);
   for(let r=0;r<H;r++)a[r]=g[r*W+c];
   const L=line(H,C[c],a);
   if(!L.ok)return -1;
   for(let r=0;r<H;r++)if(a[r]===-1&&L.forced[r]!==-1){g[r*W+c]=L.forced[r];if(!inQ[r]){inQ[r]=1;q.push(r)}}
  }
 }
 for(let i=0;i<W*H;i++)if(g[i]===-1)return 0;
 return 1;
}
let NODES=0;const CAP=150;
function dfs(g:Int8Array,W:number,H:number,R:number[][],C:number[][]):Int8Array|null{
 NODES++;
 const s=prop(g,W,H,R,C);
 if(s===-1)return null;
 if(s===1)return g;
 if(NODES>=CAP)return null;
 let br=-1,bc=1e9;
 for(let r=0;r<H;r++){
  let unk=false;const a=new Int8Array(W);
  for(let c=0;c<W;c++){a[c]=g[r*W+c];if(a[c]===-1)unk=true}
  if(!unk)continue;
  const L=line(W,R[r],a);
  if(L.count<bc){bc=L.count;br=r}
 }
 if(br<0)return g;
 let cc=-1,cm=1e9;
 for(let c=0;c<W;c++){
  if(g[br*W+c]!==-1)continue;
  const a=new Int8Array(H);
  for(let r=0;r<H;r++)a[r]=g[r*W+c];
  const L=line(H,C[c],a);
  if(L.count<cm){cm=L.count;cc=c}
 }
 if(cc<0)return g;
 for(const v of[1,0]){
  const g2=g.slice();g2[br*W+cc]=v;
  const r2=dfs(g2,W,H,R,C);
  if(r2)return r2;
  if(NODES>=CAP)return null;
 }
 return null;
}
function solveOne(W:number,H:number,R:number[][],C:number[][]){
 const g=new Int8Array(W*H).fill(-1);
 NODES=0;
 const r=dfs(g,W,H,R,C);
 if(r)return r;
 for(let rr=0;rr<H;rr++){
  let need=R[rr].reduce((s,v)=>s+v,0),unk=0;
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
