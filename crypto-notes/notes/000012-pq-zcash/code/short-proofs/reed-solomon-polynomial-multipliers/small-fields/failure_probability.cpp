// Exact failure probability of the multiplier test on words (s = 1, seeds in K = F_q), all challenges enumerated.
// usage: failure_probability q n k e r w m A gen(I|pow) offsets(0|1) trials climb seed [nodes...]
// Dom = {1..n} mod q. Reports the largest failure probability found for one denominator a combination (a) and a common denominator (b), the bound, and the bound at the best subset size.
#include "prime_field.h"
#include <omp.h>
int n,k,e,r,w,m,As,N,offs;bool powg;M B;V dom;
struct Inst{vector<M>U;M U0;}; // U[i][mu][x]
vector<M> chk; vector<unsigned> sets; // parity checks of C_N(S)
M checks(unsigned S,int d){V pts;for(int x=0;x<n;x++)if(S>>x&1)pts.push_back(x);M h;int sz=pts.size();
 for(int t=0;t<sz-d;t++){V row(n,0);for(int x:pts){long l=1;for(int y:pts)if(y!=x)l=l*md(dom[x]-dom[y])%q;l=INV[l];for(int a=0;a<t;a++)l=l*dom[x]%q;row[x]=l;}h.push_back(row);}return h;}
vector<M> chkD;
bool hasden(const vector<V>&words,int si){M a;for(auto&W:words)for(auto&h:chkD[si]){V row(r+1);for(int j=0;j<=r;j++){long z=0;for(int x=0;x<n;x++)if(h[x]){long t=(long)h[x]*W[x]%q;for(int c=0;c<j;c++)t=t*dom[x]%q;z+=t;}row[j]=z%q;}a.push_back(row);}return rankOf(a)<=r;}
vector<V> cvec; // possible block vectors c_j with multiplicity
pair<double,double> eval(const Inst&I){int ns=sets.size();vector<char>bA(ns),bB(ns);long at=1;for(int i=0;i<w;i++)at*=q;
 for(int si=0;si<ns;si++){vector<V>W;for(int i=0;i<w;i++)for(int u=0;u<m;u++)W.push_back(I.U[i][u]);bB[si]=!hasden(W,si);bA[si]=0;
  if(bB[si])for(long a=1;a<at&&!bA[si];a++){V co(w);long y=a;int lead=0;for(int i=0;i<w;i++){co[i]=y%q;y/=q;if(co[i])lead=co[i];}if(lead!=1)continue;
    vector<V>Wa(m,V(n,0));for(int u=0;u<m;u++)for(int x=0;x<n;x++){int z=0;for(int i=0;i<w;i++)z+=co[i]*I.U[i][u][x];Wa[u][x]=z%q;}if(!hasden(Wa,si))bA[si]=1;}}
 V act;for(int si=0;si<ns;si++){bool ma=bA[si],mb=bB[si];for(int sj=0;sj<ns;sj++)if(sj!=si&&(sets[sj]&sets[si])==sets[sj]){if(bA[sj])ma=false;if(bB[sj])mb=false;}if(ma||mb)act.push_back(si);}
 int nc=cvec.size();vector<vector<V>>con(e,vector<V>(nc,V(m*n)));
 for(int j=0;j<e;j++)for(int c=0;c<nc;c++)for(int u=0;u<m;u++)for(int x=0;x<n;x++){int z=0;for(int i=0;i<w;i++)z+=cvec[c][i]*I.U[i][u][x];con[j][c][u*n+x]=z%q*pev(B[j],dom[x])%q;}
 long tot=1;for(int j=0;j<e;j++)tot*=nc;long fa=0,fb=0;int W[32];
 for(long id=0;id<tot;id++){for(int u=0;u<m;u++)for(int x=0;x<n;x++)W[u*n+x]=I.U0[u][x];long y=id;for(int j=0;j<e;j++){const V&c=con[j][y%nc];y/=nc;for(int t=0;t<m*n;t++)W[t]+=c[t];}
  bool a=false,b=false;for(int si:act){if(b&&!bA[si])continue;bool ok=true;for(auto&h:chk[si]){for(int u=0;u<m&&ok;u++){int z=0;for(int x=0;x<n;x++)z+=h[x]*W[u*n+x];if(z%q)ok=false;}if(!ok)break;}
    if(ok){b=true;if(bA[si]){a=true;break;}}}fa+=a;fb+=b;}
 return {(double)fa/tot,(double)fb/tot};}
V rword(mt19937&g){V W(n,0);int ty=g()%6;if(ty==0){for(auto&x:W)x=g()%q;}else if(ty==1){int d=k+g()%(r+2);for(int x=0;x<n;x++){long t=1;for(int c=0;c<d;c++)t=t*dom[x]%q;W[x]=t;}}
 else if(ty==2){int c=1+g()%(r+1);for(int i=0;i<c;i++)W[g()%n]=g()%q;}else if(ty==3){}else{int d=1+g()%(r+1);V D(d+1),P(d);for(auto&x:D)x=g()%q;D[d]=1;for(auto&x:P)x=g()%q;for(int x=0;x<n;x++){int t=pev(D,dom[x]);W[x]=t?pev(P,dom[x])*INV[t]%q:g()%q;}}return W;}
Inst rinst(mt19937&g){Inst I;int nb=1+g()%3;vector<V>base;for(int i=0;i<nb;i++)base.push_back(rword(g));I.U.assign(w,M(m,V(n,0)));I.U0.assign(m,V(n,0));int mode=g()%3;
 auto mk=[&](){if(mode==0)return rword(g);V W(n,0);for(auto&b:base){int a=g()%q,c=(mode==2?g()%q:0);if(g()%3==0)a=0;for(int x=0;x<n;x++)W[x]=(W[x]+(a+c*dom[x])*b[x])%q;}return W;};
 for(int i=0;i<w;i++)for(int u=0;u<m;u++)if(u==0||g()%2)I.U[i][u]=mk(); if(offs&&g()%4)for(int u=0;u<m;u++)if(u==0||g()%2)I.U0[u]=(g()%2?rword(g):mk());return I;}
double bb(int NN,int nu){return binom(n,NN+nu)/binom(As-nu,NN);}
int main(int c,char**v){const char*U="failure_probability q n k e r w m A gen(I|pow) offsets(0|1) trials climb seed [nodes...]";need(c>=14,U);setq(atoi(v[1]));n=atoi(v[2]);k=atoi(v[3]);e=atoi(v[4]);r=atoi(v[5]);w=atoi(v[6]);m=atoi(v[7]);As=atoi(v[8]);powg=v[9][0]=='p';offs=atoi(v[10]);
 int trials=atoi(v[11]),climb=atoi(v[12]),seed=atoi(v[13]);V nodes;for(int i=14;i<c;i++)nodes.push_back(atoi(v[i]));need(n>0&&n<32&&n<=q&&m>0&&m<=32/n&&k>0&&e>0&&r>=0&&w>0&&offs>=0&&offs<=1&&(c==14||c==14+e),U);N=k+e-1;B=basisOf(e,nodes);for(int x=1;x<=n;x++)dom.push_back(x%q);
 for(unsigned S=0;S<(1u<<n);S++)if(__builtin_popcount(S)>=As){sets.push_back(S);chk.push_back(checks(S,N));chkD.push_back(checks(S,k+r));}
 if(powg){for(int y=0;y<q;y++)for(int a=0;a<q;a++){V x(w);long t=y;for(int i=0;i<w;i++){x[i]=t;t=t*a%q;}cvec.push_back(x);}}else{long at=1;for(int i=0;i<w;i++)at*=q;for(long a=0;a<at;a++){V x(w);long y=a;for(int i=0;i<w;i++){x[i]=y%q;y/=q;}cvec.push_back(x);}}
 double de=powg?(w-1.0)/q:0,eta=de+(1-de)/q,eps=bb(N,r+1)*pow(eta,r+1);for(int o=0;o<=r-e;o++)eps+=bb(k+o,2*o+1)*pow(eta,e+o);
 double best=1e9;for(int a=N+r+1;a<=As;a++)best=min(best,binom(n,a)/binom(As-r-1,a-r-1));double eps2=eps+(best-bb(N,r+1))*pow(eta,r+1);
 double ma=0,mb=0;long cnt=0;
 #pragma omp parallel for schedule(dynamic,1)
 for(int t=0;t<trials;t++){mt19937 g(seed*100003+t);Inst I=rinst(g);auto p=eval(I);double la=p.first,lb=p.second;
  for(int s=0;s<climb;s++){Inst J=I;int ch=1+g()%2;for(int z=0;z<ch;z++){int i=g()%(w+offs),u=g()%m,x=g()%n;(i<w?J.U[i][u][x]:J.U0[u][x])=g()%q;}auto p2=eval(J);la=max(la,p2.first);lb=max(lb,p2.second);if(p2.second>=p.second){I=J;p=p2;}}
  #pragma omp critical
  {ma=max(ma,la);mb=max(mb,lb);cnt+=1+climb;}}
 printf("q=%d n=%d k=%d e=%d r=%d w=%d m=%d A=%d gen=%s offs=%d basis=%s inst=%ld: max fail(a)=%.5f max fail(b)=%.5f eps=%.5f (best subset size: %.5f) %s\n",q,n,k,e,r,w,m,As,v[9],offs,nodes.empty()?"mono":"lagr",cnt,ma,mb,eps,eps2,(mb>eps2+1e-12)?"(b) EXCEEDS":"ok");}
