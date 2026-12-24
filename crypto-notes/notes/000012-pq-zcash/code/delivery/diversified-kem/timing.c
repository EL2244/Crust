// timings: single-core CPU time, median and minimum of 101 x 20 calls; Dec includes K; key expanded
#include "kem.c"
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
static double now(){struct timespec t;clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t);return t.tv_sec*1e6+t.tv_nsec/1e3;}
static int cmp(const void*a,const void*b){double x=*(double*)a-*(double*)b;return x<0?-1:x>0;}
static void R(void*p,int n){for(u8*q=p;n--;)*q++=rand();}
int main(){dk_init();static Key k;static Mat X;static u8 dk[32],d[16],adr[1584],mu[32],ad[32],c[20][LC],z[20][LC],P[144],K[32];static u32 w[6336] AL,e[1280] AL,u[M] AL,v[N] AL;static i16 y[4*M] AL,y2[4*M] AL;enum{NO=12};static double t[NO][101];long nk[NO];int ok=0;
 R(dk,32);dk_key(&k,dk);R(ad,32);R(w,sizeof w);
 for(int r=0;r<101;r++){for(int i=0;i<20;i++){R(d,16);dk_addr(adr,&k,d);R(mu,30);dk_enc(c[i],P,adr,mu,ad);R(z[i],LC);}
  for(int h=0;h<NO;h++){NK=0;lift(y2,u,v,z[0]);double x=now();for(int i=0;i<20;i++)switch(h){
   case 0:ok+=dk_dec(P,&k,c[i],ad);dk_k(K,P,dk,32);break;case 1:ok+=dk_dec(P,&k,z[i],ad);dk_k(K,P,dk,32);break;case 2:mu[0]++;dk_enc(z[i],P,adr,mu,ad);dk_k(K,P,dk,32);break;case 3:d[0]++;dk_addr(adr,&k,d);break;case 4:{static Key k2;dk_key(&k2,z[i]);}break;
   case 5:lift(y,u,v,z[i]);break;case 6:head(P,y2,v,&k,z[i],ad);break;case 7:O8(tC,w,sizeof w,z[i],144);break;case 8:wide(e,w,1280);w[0]+=e[3];break;case 9:nar((i32*)u,w);w[1]+=u[1];break;case 10:xp(&X,z[i]);break;case 11:O(tH,K,32,z[i],LB);}
   t[h][r]=(now()-x)/20;nk[h]=NK/20;}}
 printf("ok %d/2020;",ok);for(int j=0;j<NO;j++)qsort(t[j],101,8,cmp),printf(" %s %.1f/%.1f",(char*[]){"Dec valid","random","Enc","Addr","Key","| lift","head a key","Gc","wide1280","nar","X","Hb"}[j],t[j][50],t[j][0]);printf(" us (median/min); Keccak calls Dec %ld Enc %ld Addr %ld\n",nk[0],nk[2],nk[3]);}
