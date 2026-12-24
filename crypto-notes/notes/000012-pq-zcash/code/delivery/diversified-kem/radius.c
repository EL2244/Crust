// decoder radius: any noise whose four largest moduli sum to at most q - 2^12 decodes; control: sums of q + 2^13 on a weight-4 word do not
#include "kem.c"
#include <stdio.h>
#include <stdlib.h>
static u64 s=88172645463325252ULL;static u64 r(){s^=s<<13;s^=s>>7;s^=s<<17;return s;}
int main(){int fail=0;for(int ctl=0;ctl<2;ctl++){long bad=0,T=2000000;for(long t=0;t<T;t++){u8 mu[32],m2[32],w[N+64];for(int i=0;i<32;i++)mu[i]=r();mu[30]&=127;mu[31]=0;encode(w,mu);i64 B=(1LL<<32)+(ctl?8192:-4096),x[4],e[N];
  do{x[3]=r()%(B/4+1);if(t%3==0)x[3]=B/4-r()%3;x[2]=x[3]+r()%((B-4*x[3])/3+1);x[1]=x[2]+r()%((B-x[3]-3*x[2])/2+1);x[0]=B-x[1]-x[2]-x[3];}while(x[0]>1LL<<31);
  int a=r()&255,b=1+r()%255,c;do c=1+r()%255;while(c==b);int p[4]={a,a^b,a^c,t%4||ctl?a^b^c:0};if(!(t%4||ctl))do p[3]=r()&255;while(p[3]==p[0]||p[3]==p[1]||p[3]==p[2]);
  for(int i=0;i<N;i++)e[i]=ctl?0:t%2?x[3]:r()%(x[3]+1);for(int i=0;i<4;i++)e[p[i]]=x[i];i32 L[N];for(int i=0;i<N;i++){u32 z=((u32)w[i]<<31)+(u32)(r()&1?e[i]:-e[i]),g=(i32)z>>31;L[i]=(i32)((1u<<30)-((z^g)-g))>>10;}
  decode(m2,L);bad+=!!memcmp(mu,m2,32);}printf("%s: wrong %ld of %ld\n",ctl?"control":"at the radius",bad,T);fail|=bad!=(ctl?T:0);}return fail;}
