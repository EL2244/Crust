// least hash share a at which re-mining a full tip pays. Long races, first-seen ties, issuance 1 a block. phi = the miner's mean fee share a block interval, cap 2 phi a block, tip holds 2 phi (full).
// retarget 0: fixed difficulty; retarget 1: orphaned blocks lower the difficulty, so the miner gains a for each. The factors scale phi, as a payment for trie updates would.
function V(a,phi,RT){const M=120;const v=Array.from({length:M+2},()=>new Float64Array(M+2));
 for(let j=M;j>=1;j--)for(let i=j+1;i>=0;i--){const base=i?i+(i-1)*phi:0;
  if(i==j+1){v[i][j]=i+Math.min(2*phi*i,phi*(2+(j-1)+(i-1)))-base+a*j*RT;continue}
  const stop=-base+a*i*RT;const go=j<M?a*v[i+1][j]+(1-a)*v[i][j+1]:stop;v[i][j]=Math.max(stop,go)}
 return v[0][1]}
for(const RT of [0,1])for(const r of [0.001,0.05,0.1,0.2,0.3,0.4,0.5]){const o=[];for(const mul of [1,1.0625,1.125,1.25,1.5]){let lo=0,hi=.5;for(let k=0;k<14;k++){const m=(lo+hi)/2;V(m,r*mul,RT)>1e-9?hi=m:lo=m}o.push(hi.toFixed(3))}console.log("retarget",RT,"phi",r,"threshold a for x1,1.06,1.125,1.25,1.5:",o.join(" "))}
