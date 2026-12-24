// Short agreement sets, within unique decoding: number of theta such that sum theta^j W_j fits degree < k on some T, |T| >= n-r, where not all W_j do.
// Exhaustive over classes modulo the code for d=1, sampled near-codeword families for d=2. usage: short_sets q n k r d samples
#include "prime_field.h"
#include <omp.h>
int main(int c,char**v){const char*use="short_sets q n k r d samples";need(c==7,use);setq(atoi(v[1]));int a=atoi(v[2]),K=atoi(v[3]),ep=atoi(v[4]),de=atoi(v[5]);long sm=atol(v[6]);need(K>0&&K<a&&a<=q&&a<31&&a-K<=16&&countable(a)&&ep>=0&&(de==1||de==2),use);int p=a-K;long tot=1;for(int i=0;i<p;i++)tot*=q;
 M H(p,V(a));for(int x=0;x<a;x++){long l=1;for(int y=0;y<a;y++)if(y!=x)l=l*md(x-y)%q;l=INV[l];for(int t=0;t<p;t++){H[t][x]=l;l=l*x%q;}}
 vector<int>sup(tot,-1);vector<long>close;long aw=1;for(int i=0;i<a;i++)aw*=q; // error support of the unique error word of weight <= r
 for(long id=0;id<aw;id++){long y=id;int wt=0,S=0;V e(a);for(int x=0;x<a;x++){e[x]=y%q;y/=q;if(e[x]){wt++;S|=1<<x;}}if(wt>ep)continue;long s=0;for(int t=0;t<p;t++){int z=0;for(int x=0;x<a;x++)z+=H[t][x]*e[x];s=s*q+z%q;}if(sup[s]>=0&&sup[s]!=S){puts("not unique");return 1;}sup[s]=S;close.push_back(s);}
 auto dig=[&](long s,int*d){for(int t=p-1;t>=0;t--){d[t]=s%q;s/=q;}};int mx=0;long N=de==1?tot:sm;
 #pragma omp parallel for schedule(dynamic,16) reduction(max:mx)
 for(long i=0;i<N;i++){int d[3][16];mt19937 g(i);for(long j=0;j<(de==1?tot:1000);j++){long s[3];
   if(de==1){s[0]=i;s[1]=j;dig(i,d[0]);dig(j,d[1]);}else{int w[3][16];for(int l=0;l<3;l++)dig(close[g()%close.size()],w[l]);int h=INV[2]; // values at theta=0,1,-1 are close
     for(int t=0;t<p;t++){d[0][t]=w[0][t];d[1][t]=md(w[1][t]-w[2][t])*h%q;d[2][t]=md((w[1][t]+w[2][t])*h-w[0][t]);}for(int l=0;l<3;l++){s[l]=0;for(int t=0;t<p;t++)s[l]=s[l]*q+d[l][t];}}
   int U=0;bool all=true;for(int l=0;l<=de;l++){if(sup[s[l]]<0)all=false;else U|=sup[s[l]];}int cnt=0;
   for(int x=0;x<q;x++){long z=0;for(int t=0;t<p;t++)z=z*q+(d[0][t]+x*d[1][t]+(de>1?x*x*d[2][t]:0))%q;if(sup[z]>=0&&(!all||(U&~sup[z])))cnt++;}mx=max(mx,cnt);}}
 printf("q=%d n=%d k=%d r=%d d=%d: max exceptional %d, bound %d\n",q,a,K,ep,de,mx,a*de);}
