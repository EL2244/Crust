// usage: columns CELLS TRIALS (negative TRIALS: last message shifted by a codeword with 175 zeros; ROWS=1: cheats in the row steps). ZW=1: zero weights; ZW=2: also zero diagonal weight
#include "../../../shared/simd/primitives.h"
#include <math.h>
int lc_init(int),lc_open(u8*,const void*),lcv_commit(const u8*,u8*,const void*,int,void*,int),lcv_open(const u8*,u8*,const void*,const void*,const void*);void*lc_cells(),*lc_w(),*lc_rnd(int*),lc_rand(const void*,int),lc_commit(u8*,const void*,int,void*,int),b3hash(void*,int,const void*,const void*,int),lc_mkev(int);u8*lc_buf();double lc_law(int);extern int lc_cheat;
static u64 sd[8];static u8 pre[448],st[32],sv[32];static u128 c[32],d[32],*x,*w,v;static int N,by;
static void pv(){sd[0]++;sd[5]++;lc_rand(sd,N-300);lc_commit(st,pre,448,c,21);lc_open(st,c);}static int vf(u128 e){v=e;for(int i=0;i<N;i++)v^=kf(x[i],w[i]);return lcv_commit(lc_buf(),sv,pre,448,d,21)|lcv_open(lc_buf(),sv,w,d,&v);}
int main(int n,char**a){if(n<3)return fputs("usage: columns CELLS TRIALS\n",stderr),2;N=atoi(a[1]);int nt=atoi(a[2]);by=lc_init(N);x=lc_cells();w=lc_w();b3hash(x,16*N,0,"a",1);b3hash(w,16*N,0,"b",1);int zw=getenv("ZW")?atoi(getenv("ZW")):0;if(zw)memset(w,0,16*N);pv();printf("bytes %d verifier %d\n",by,vf(0));
 if(nt>0){int ok=0,ac=0,fa=0,oc=0;for(int i=0;i<nt;i++){pv();ok+=!vf(0);fa+=!vf(1+i);for(int j=0;j<10;j++){u8*p=j?lc_buf()+rand()%(j>2?by:132):pre+rand()%448;int m=1<<rand()%8;*p^=m;ac+=!vf(0);*p^=m;}lc_cheat=1;if(!i)lc_mkev(20);pv();fa+=!vf(1);lc_cheat=-64;pv();oc+=!vf(0);lc_cheat=0;}printf("honest %d/%d flips %d/%d false claim %d/%d 64 columns off the code %d/%d\n",ok,nt,ac,10*nt,fa,2*nt,oc,nt);}

#ifdef ZKT
 {int M,W;u8*b=lc_buf();static u64 b0[8200],J[60000][800];int lc_off(int),o1=lc_off(0),o2=lc_off(1);W=(o2-o1)/8;int rk=0,kd=lc_off(2);static int pi[60000];memset(pi,-1,sizeof pi);
  for(int i=-1;i<3*kd*128;i++){lc_rand(sd,N-300);u8*m=lc_rnd(&M);if(i>=0)m[i/8]^=1<<i%8;lc_commit(st,pre,448,c,21);if(zw>1)c[0]=0;lc_open(st,c);u64*r=J[rk];memcpy(r,b+o1,8*W);if(i<0){memcpy(b0,r,8*W);continue;}for(int j=0;j<W;j++)r[j]^=b0[j];
   for(int j=0;j<W;j++)while(r[j]){int p=64*j+__builtin_ctzll(r[j]);if(pi[p]<0){pi[p]=rk++;j=W;break;}u64*z=J[pi[p]];for(int k=j;k<W;k++)r[k]^=z[k];}}printf("rank of row messages and y in the three mask rows: %d of %d bits, deficit %d\n",rk,64*W,64*W-rk);return 0;}
#endif
 if(getenv("ROWS")){extern int lc_toy,lc_coin;int q[]={1,2,-1,-2};for(int k=0;k<4;k++){lc_toy=q[k];int a=0,o=0;for(int i=0;i<400;i++){pv();int g=!vf(1);a+=g;o+=g&&lc_coin>(lc_toy==1?6:14);}printf("row step radix %d, %s coins: wins %d/400, off root %d, predicted %.0f\n",k&1?8:4,k<2?"toy 32":"full",a,o,k>1?0:400*(k?14:6)/32.);}return 0;}
 if(nt<0)for(int k=0;k<=40;k+=20){lc_mkev(k);lc_cheat=1;int ac=0;for(int i=0;i<-nt;i++)pv(),ac+=!vf(1);printf("step 16, %d seeded zeros: wins %d/%d predicted %.1f\n",64-k,ac,-nt,-nt*exp2(lc_law(k)));}}
