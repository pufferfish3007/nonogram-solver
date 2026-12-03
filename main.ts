import { mkdirSync,readdirSync,readFileSync,writeFileSync } from 'node:fs';
import { join } from 'node:path';
const WS={
F: new Uint8Array(71 * 36),G: new Uint8Array(71 * 36),
C: new Uint32Array(71 * 36),fit: new Uint8Array(36 * 71),
forced: new Int8Array(70),line: new Int8Array(70),
w1: new Float64Array(70),w0: new Float64Array(70),
bp: new Float64Array(36 * 71),
P: new Float64Array(71 * 36),S: new Float64Array(71 * 36),
};
function ls(x,b) {
const n=x.length,k=b.length,W=k + 1;
const { F,G,fit,forced }=WS;
F.fill(0,0,(n + 1) * W);G.fill(0,0,(n + 1) * W);fit.fill(0);forced.fill(-1);
let unk=0;
for (let i=0;i < n;i++) if (x[i]===-1) unk++;
if (!unk) {
const bl=[];let run=0;
for (let i=0;i < n;i++) {
if (x[i]===1) run++;
else if (run) { bl.push(run);run=0;}
}
if (run) bl.push(run);
return { c: bl.length!==k||bl.some((v,i) => v!==b[i]),f: forced };
}
for (let j=0;j < k;j++)
for (let s=0;s + b[j] <= n;s++) {
let ok=1;
for (let t=s;t < s + b[j];t++) if (x[t]===0) { ok=0;break;}
fit[j * 71 + s]=ok;
}
const at=(A,i,j) => A[i * W + j];
const set=(A,i,j,v) => { A[i * W + j]=v;};
set(F,0,0,1);
for (let i=1;i <= n;i++) set(F,i,0,at(F,i - 1,0)&&x[i - 1]!==1?1:0);
for (let j=1;j <= k;j++) {
const bl=b[j - 1];
for (let i=1;i <= n;i++) {
let v=(at(F,i - 1,j)&&x[i - 1]!==1)?1:0;
if (!v&&i >= bl) {
const s=i - bl;
if (fit[(j - 1) * 71 + s]&&(s===0||x[s - 1]!==1)&&(s===0?j - 1===0:at(F,s - 1,j - 1))) v=1;
}
set(F,i,j,v);
}
}
set(G,n,k,1);
for (let i=n - 1;i >= 0;i--) set(G,i,k,at(G,i + 1,k)&&x[i]!==1?1:0);
for (let j=k - 1;j >= 0;j--) {
const bl=b[j];
for (let i=n - 1;i >= 0;i--) {
let v=(at(G,i + 1,j)&&x[i]!==1)?1:0;
if (!v&&fit[j * 71 + i]) {
const e=i + bl;
const suf=e===n?(j + 1===k?1:0):(x[e]!==1?at(G,e + 1,j + 1):0);
if (suf) v=1;
}
set(G,i,j,v);
}
}
if (!at(F,n,k)) return { c: true,f: forced };
for (let p=0;p < n;p++) {
if (x[p]!==-1) continue;
let ce=0;
for (let j=0;j <= k;j++) if (at(F,p,j)&&at(G,p + 1,j)) { ce=1;break;}
let cf=0;
for (let j=0;j < k&&!cf;j++) {
const bl=b[j];
for (let s=p - bl + 1;s <= p;s++) {
if (s < 0||!fit[j * 71 + s]) continue;
const pre=s===0?(j===0?1:0):(x[s - 1]!==1?at(F,s - 1,j):0);
const e=s + bl;
const suf=e===n?(j + 1===k?1:0):(x[e]!==1?at(G,e + 1,j + 1):0);
if (pre&&suf) { cf=1;break;}
}
}
if (!ce&&!cf) return { c: true,f: forced };
if (cf&&!ce) forced[p]=1;
else if (ce&&!cf) forced[p]=0;
}
return { c: false,f: forced };
}
function cntP(x,b,cap) {
const n=x.length,k=b.length,W=k + 1;
const { C,fit }=WS;
C.fill(0,0,(n + 1) * W);fit.fill(0);
for (let j=0;j < k;j++)
for (let s=0;s + b[j] <= n;s++) {
let ok=1;
for (let t=s;t < s + b[j];t++) if (x[t]===0) { ok=0;break;}
fit[j * 71 + s]=ok;
}
const at=(i,j) => C[i * W + j];
const set=(i,j,v) => { C[i * W + j]=v > cap?cap:v;};
set(0,0,1);
for (let i=1;i <= n;i++) set(i,0,at(i - 1,0)&&x[i - 1]!==1?at(i - 1,0):0);
for (let j=1;j <= k;j++) {
const bl=b[j - 1];
for (let i=1;i <= n;i++) {
let v=(at(i - 1,j)&&x[i - 1]!==1)?at(i - 1,j):0;
if (i >= bl) {
const s=i - bl;
if (fit[(j - 1) * 71 + s]&&(s===0||x[s - 1]!==1)) v += s===0?(j - 1===0?1:0):at(s - 1,j - 1);
}
set(i,j,v);
}
}
return at(n,k);
}
function enmP(x,b) {
const n=x.length,out=[];
const cur=new Int8Array(n);
(function rec(j,pos) {
if (j===b.length) {
for (let i=pos;i < n;i++) if (x[i]===1) return;
out.push(cur.slice());
return;
}
for (let s=pos;s + b[j] <= n;s++) {
let ok=true;
for (let t=s;t < s + b[j];t++) if (x[t]===0) { ok=false;break;}
if (!ok) continue;
if (s > 0&&x[s - 1]===1) continue;
const e=s + b[j];
if (e < n&&x[e]===1) continue;
for (let t=s;t < e;t++) cur[t]=1;
rec(j + 1,e + 1);
for (let t=s;t < e;t++) cur[t]=0;
}
})(0,0);
return out.filter((p) => {
for (let i=0;i < n;i++) {
if (x[i]===1&&p[i]!==1) return false;
if (x[i]===0&&p[i]!==0) return false;
}
return true;
});
}
function lm(x,b) {
const n=x.length,k=b.length,W=k + 1;
const { fit }=WS;
fit.fill(0);
for (let j=0;j < k;j++)
for (let s=0;s + b[j] <= n;s++) {
let ok=1;
for (let t=s;t < s + b[j];t++) if (x[t]===0) { ok=0;break;}
fit[j * 71 + s]=ok;
}
const P=new Float64Array((n + 1) * W);
const S=new Float64Array((n + 1) * W);
const atP=(i,j) => P[i * W + j];
const atS=(i,j) => S[i * W + j];
P[0]=1;
for (let i=1;i <= n;i++) P[i * W]=atP(i - 1,0)&&x[i - 1]!==1?atP(i - 1,0):0;
for (let j=1;j <= k;j++) {
const bl=b[j - 1];
for (let i=1;i <= n;i++) {
let v=(atP(i - 1,j)&&x[i - 1]!==1)?atP(i - 1,j):0;
if (i >= bl) {
const s=i - bl;
if (fit[(j - 1) * 71 + s]&&(s===0||x[s - 1]!==1)) v += s===0?(j - 1===0?1:0):atP(s - 1,j - 1);
}
P[i * W + j]=v;
}
}
S[n * W + k]=1;
for (let i=n - 1;i >= 0;i--) S[i * W + k]=atS(i + 1,k)&&x[i]!==1?atS(i + 1,k):0;
for (let j=k - 1;j >= 0;j--) {
const bl=b[j];
for (let i=n - 1;i >= 0;i--) {
let v=(atS(i + 1,j)&&x[i]!==1)?atS(i + 1,j):0;
if (fit[j * 71 + i]) {
const e=i + bl;
const suf=e===n?(j + 1===k?1:0):(x[e]!==1?atS(e + 1,j + 1):0);
v += suf;
}
S[i * W + j]=v;
}
}
const T=atP(n,k);
if (T===0) return null;
const prob=new Float64Array(n);
for (let p=0;p < n;p++) {
if (x[p]===1) { prob[p]=1;continue;}
if (x[p]===0) { prob[p]=0;continue;}
let fill=0;
for (let j=0;j < k;j++) {
const bl=b[j];
for (let s=p - bl + 1;s <= p;s++) {
if (s < 0||!fit[j * 71 + s]) continue;
const pre=s===0?(j===0?1:0):(x[s - 1]!==1?atP(s - 1,j):0);
const e=s + bl;
const suf=e===n?(j + 1===k?1:0):(x[e]!==1?atS(e + 1,j + 1):0);
fill += pre * suf;
}
}
prob[p]=fill / T;
}
return prob;
}
function prop(g,W,H,RC,CC,st,seedR,seedC) {
const rowQ=[],colQ=[];
const inR=new Uint8Array(H),inC=new Uint8Array(W);
const sR=seedR||[...Array(H).keys()];
const sC=seedC||[...Array(W).keys()];
for (const r of sR) { rowQ.push(r);inR[r]=1;}
for (const c of sC) { colQ.push(c);inC[c]=1;}
const line=WS.line;
while (rowQ.length||colQ.length) {
while (rowQ.length) {
const r=rowQ.pop();inR[r]=0;
for (let c=0;c < W;c++) line[c]=g[r * W + c];
if (st) st.lines++;
const { c: contra,f: forced }=ls(line.subarray(0,W),RC[r]);
if (contra) return 'contradiction';
for (let c=0;c < W;c++) {
if (forced[c]!==-1&&g[r * W + c]===-1) {
g[r * W + c]=forced[c];
if (!inC[c]) { colQ.push(c);inC[c]=1;}
}
}
}
while (colQ.length) {
const c=colQ.pop();inC[c]=0;
for (let r=0;r < H;r++) line[r]=g[r * W + c];
if (st) st.lines++;
const { c: contra,f: forced }=ls(line.subarray(0,H),CC[c]);
if (contra) return 'contradiction';
for (let r=0;r < H;r++) {
if (forced[r]!==-1&&g[r * W + c]===-1) {
g[r * W + c]=forced[r];
if (!inR[r]) { rowQ.push(r);inR[r]=1;}
}
}
}
}
return 'ok';
}
function dfs(g,W,H,RC,CC,budget,st,seedR,seedC) {
if (st) st.nodes++;
if (st&&st.nodes > budget) return null;
if (prop(g,W,H,RC,CC,st,seedR,seedC)==='contradiction') return null;
let solved=true;
for (let i=0;i < g.length;i++) if (g[i]===-1) { solved=false;break;}
if (solved) return g;
const line=WS.line;
let best=null;
for (let r=0;r < H;r++) {
let unk=0;
for (let c=0;c < W;c++) { line[c]=g[r * W + c];if (line[c]===-1) unk++;}
if (unk&&(!best||unk < best.unk)) best={ row: true,idx: r,unk };
if (unk===1) break;
}
if (!best||best.unk > 1) {
for (let c=0;c < W;c++) {
let unk=0;
for (let r=0;r < H;r++) { line[r]=g[r * W + c];if (line[r]===-1) unk++;}
if (unk&&(!best||unk < best.unk)) best={ row: false,idx: c,unk };
if (unk===1) break;
}
}
if (!best) return null;
if (best.row) {
for (let c=0;c < W;c++) line[c]=g[best.idx * W + c];
best.cnt=cntP(line.subarray(0,W),RC[best.idx],1e9);
best.prob=lm(line.subarray(0,W),RC[best.idx]);
} else {
for (let r=0;r < H;r++) line[r]=g[r * W + best.idx];
best.cnt=cntP(line.subarray(0,H),CC[best.idx],1e9);
best.prob=lm(line.subarray(0,H),CC[best.idx]);
}
const orderPl=(pls,prob) => {
const sc=pls.map((p) => {
let s=0;
for (let i=0;i < p.length;i++) {
const q=Math.min(0.999999999,Math.max(0.000000001,prob[i]));
s += p[i]===1?Math.log(q):Math.log(1 - q);
}
return { p,s };
});
sc.sort((a,b) => b.s - a.s);
return sc.map((o) => o.p);
};
if (best.row) {
if (best.cnt <= 32) {
for (const p of orderPl(enmP(line.subarray(0,W),RC[best.idx]),best.prob)) {
const h=g.slice();
const ch=[];
for (let c=0;c < W;c++) {
if (h[best.idx * W + c]===-1) ch.push(c);
h[best.idx * W + c]=p[c];
}
const res=dfs(h,W,H,RC,CC,budget,st,[],ch);
if (res) return res;
if (st&&st.nodes > budget) return null;
}
return null;
}
let cell=-1,cp=0.5,bu=1;
for (let c=0;c < W;c++) {
if (line[c]===-1) {
const u=Math.abs(best.prob[c] - 0.5);
if (u < bu) { bu=u;cell=best.idx * W + c;cp=best.prob[c];}
}
}
for (const v of cp >= 0.5?[1,0]:[0,1]) {
const h=g.slice();h[cell]=v;
const res=dfs(h,W,H,RC,CC,budget,st,[best.idx],[cell % W]);
if (res) return res;
if (st&&st.nodes > budget) return null;
}
return null;
}
if (best.cnt <= 32) {
for (const p of orderPl(enmP(line.subarray(0,H),CC[best.idx]),best.prob)) {
const h=g.slice();
const ch=[];
for (let r=0;r < H;r++) {
if (h[r * W + best.idx]===-1) ch.push(r);
h[r * W + best.idx]=p[r];
}
const res=dfs(h,W,H,RC,CC,budget,st,ch,[]);
if (res) return res;
if (st&&st.nodes > budget) return null;
}
return null;
}
let cell=-1,cp=0.5,bu=1;
for (let r=0;r < H;r++) {
if (line[r]===-1) {
const u=Math.abs(best.prob[r] - 0.5);
if (u < bu) { bu=u;cell=r * W + best.idx;cp=best.prob[r];}
}
}
for (const v of cp >= 0.5?[1,0]:[0,1]) {
const h=g.slice();h[cell]=v;
const res=dfs(h,W,H,RC,CC,budget,st,[Math.floor(cell / W)],[best.idx]);
if (res) return res;
if (st&&st.nodes > budget) return null;
}
return null;
}
function wm(q,b) {
const n=q.length,k=b.length,W=k + 1;
const { w1,w0,bp,P,S }=WS;
for (let i=0;i < n;i++) {
let v=q[i];
if (v!==0&&v!==1) v=Math.min(0.999,Math.max(0.001,v));
w1[i]=v;w0[i]=1 - v;
}
bp.fill(0);
for (let j=0;j < k;j++)
for (let s=0;s + b[j] <= n;s++) {
let v=1;
for (let t=s;t < s + b[j];t++) v *= w1[t];
bp[j * 71 + s]=v;
}
P.fill(0,0,(n + 1) * W);S.fill(0,0,(n + 1) * W);
const atP=(i,j) => P[i * W + j];
const atS=(i,j) => S[i * W + j];
P[0]=1;
for (let i=1;i <= n;i++) P[i * W]=atP(i - 1,0) * w0[i - 1];
for (let j=1;j <= k;j++) {
const bl=b[j - 1];
for (let i=1;i <= n;i++) {
let v=atP(i - 1,j) * w0[i - 1];
if (i >= bl) {
const s=i - bl;
if (bp[(j - 1) * 71 + s] > 0) {
const pre=s===0?(j - 1===0?1:0):atP(s - 1,j - 1) * w0[s - 1];
v += pre * bp[(j - 1) * 71 + s];
}
}
P[i * W + j]=v;
}
}
S[n * W + k]=1;
for (let i=n - 1;i >= 0;i--) S[i * W + k]=atS(i + 1,k) * w0[i];
for (let j=k - 1;j >= 0;j--) {
const bl=b[j];
for (let i=n - 1;i >= 0;i--) {
let v=atS(i + 1,j) * w0[i];
if (bp[j * 71 + i] > 0) {
const e=i + bl;
const suf=e===n?(j + 1===k?1:0):atS(e + 1,j + 1) * w0[e];
v += bp[j * 71 + i] * suf;
}
S[i * W + j]=v;
}
}
const T=atP(n,k);
if (T===0) return null;
const prob=new Float64Array(n);
for (let p=0;p < n;p++) {
if (w1[p]===1) { prob[p]=1;continue;}
if (w1[p]===0) { prob[p]=0;continue;}
let fill=0;
for (let j=0;j < k;j++) {
const bl=b[j];
for (let s=p - bl + 1;s <= p;s++) {
if (s < 0||bp[j * 71 + s]===0) continue;
const pre=s===0?(j===0?1:0):atP(s - 1,j) * w0[s - 1];
const e=s + bl;
const suf=e===n?(j + 1===k?1:0):atS(e + 1,j + 1) * w0[e];
fill += pre * bp[j * 71 + s] * suf;
}
}
prob[p]=fill / T;
}
return prob;
}
function swp(rm,cm,fixed,W,H,RC,CC,priorOdds,damp,beliefs) {
const N=W * H;
const q=new Float64Array(Math.max(W,H));
const cl=(v) => Math.min(0.999999,Math.max(0.000001,v));
const lo=(p) => Math.log(cl(p) / (1 - cl(p)));
const sig=(l) => 1 / (1 + Math.exp(-Math.max(-13,Math.min(13,l))));
for (let r=0;r < H;r++) {
for (let c=0;c < W;c++) {
const i=r * W + c;
q[c]=fixed[i]!==-1?fixed[i]:sig(Math.log(priorOdds) + lo(cm[i]));
}
const m=wm(q.subarray(0,W),RC[r]);
if (!m) return null;
for (let c=0;c < W;c++) {
const i=r * W + c;
if (fixed[i]!==-1) { rm[i]=fixed[i];continue;}
rm[i]=sig((1 - damp) * lo(rm[i]) + damp * (lo(m[c]) - lo(q[c])));
}
}
for (let c=0;c < W;c++) {
for (let r=0;r < H;r++) {
const i=r * W + c;
q[r]=fixed[i]!==-1?fixed[i]:sig(Math.log(priorOdds) + lo(rm[i]));
}
const m=wm(q.subarray(0,H),CC[c]);
if (!m) return null;
for (let r=0;r < H;r++) {
const i=r * W + c;
if (fixed[i]!==-1) { cm[i]=fixed[i];continue;}
cm[i]=sig((1 - damp) * lo(cm[i]) + damp * (lo(m[r]) - lo(q[r])));
}
}
let maxD=0;
for (let i=0;i < N;i++) {
const nb=fixed[i]!==-1?fixed[i]:sig(Math.log(priorOdds) + lo(rm[i]) + lo(cm[i]));
const d=Math.abs(nb - beliefs[i]);
if (d > maxD) maxD=d;
beliefs[i]=nb;
}
return maxD;
}
function bp(W,H,RC,CC) {
const N=W * H;
let tf=0;
for (const cl of [...RC,...CC]) for (const b of cl) tf += b;
const density=tf / (2 * N);
const priorOdds=density / (1 - density);
const fixed=new Int8Array(N).fill(-1);
const rm=new Float64Array(N).fill(density);
const cm=new Float64Array(N).fill(density);
const beliefs=new Float64Array(N).fill(density);
for (let it=0;it < 60;it++) {
const d=swp(rm,cm,fixed,W,H,RC,CC,priorOdds,0.5,beliefs);
if (d===null) return null;
if (d < 1e-3) break;
}
return beliefs;
}
function solve(W,H,RC,CC) {
const N=W * H;
const st={ nodes: 0,lines: 0 };
{
const g=new Int8Array(N).fill(-1);
const res=dfs(g,W,H,RC,CC,200,st);
if (res) return res;
}
const beliefs=bp(W,H,RC,CC);
if (!beliefs) {
const g=new Int8Array(N);
return g;
}
const attempts=[[0.99,0,1500],[0.999,0,800],[0.9999,0,800],[0.99,20,1500],[0.999,20,800],[0.9999,20,800]];
for (const [thresh,drop,budget] of attempts) {
const cands=[];
for (let i=0;i < N;i++) {
if (beliefs[i] >= thresh||beliefs[i] <= 1 - thresh) cands.push([Math.abs(beliefs[i] - 0.5),i]);
}
cands.sort((a,b) => a[0] - b[0]);
const dropSet=new Set(cands.slice(0,drop).map((c) => c[1]));
const g=new Int8Array(N).fill(-1);
for (let i=0;i < N;i++) {
if (dropSet.has(i)) continue;
if (beliefs[i] >= thresh) g[i]=1;
else if (beliefs[i] <= 1 - thresh) g[i]=0;
}
const st2={ nodes: 0,lines: 0 };
const res=dfs(g,W,H,RC,CC,budget,st2);
if (res) return res;
}
const g=new Int8Array(N);
for (let i=0;i < N;i++) g[i]=beliefs[i] >= 0.5?1:0;
return g;
}
function parse(text) {
const lines=text.trim().split('\n');
const [W,H]=lines[0].trim().split(/\s+/).map(Number);
const parse=(s) => (s.trim()==='0'?[]:s.trim().split(/\s+/).map(Number));
return { W,H,RC: lines.slice(1,1 + H).map(parse),CC: lines.slice(1 + H,1 + H + W).map(parse) };
}
const I=process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O=process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
for (const id of readdirSync(I).sort()) {
const { W,H,RC,CC }=parse(readFileSync(join(I,id,'puzzle.txt'),'utf8'));
const grid=solve(W,H,RC,CC);
const rows=[];
for (let r=0;r < H;r++) {
let s='';
for (let c=0;c < W;c++) s += grid[r * W + c]===1?'#':'.';
rows.push(s);
}
mkdirSync(join(O,id),{ recursive: true });
writeFileSync(join(O,id,'solution.txt'),rows.join('\n') + '\n');
}
