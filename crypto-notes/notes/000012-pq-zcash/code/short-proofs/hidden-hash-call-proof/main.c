// Prover, verifier and tests. Arguments: R4 G J C n queries s rho grind mu paths extra-cells grind64 reps mode [blocks live]
// 27*R4*8*G copies of J rounds, C segments per call. mode: 0 no trials (only the timed proofs), N>0 N soundness trials, -N N simulation trials, cheat: adaptive cheater.
// Sizes and test counts go to stdout, times to stderr. With reps 0 the program makes one proof, checks its witness and stops. The printed "coins" counts the rounds between the weights of step 2 and the gadget.
#include <sys/mman.h>
#include <time.h>
#include "commitment/fields.h"
#include "transcript.h"
#include "commitment/encode.h"
u128 ly_round(const u128*,int,int);
#include "layer/core.h"
#include "statement.h"
// The two hooks let commitment/test.c play a cheating prover. Here they do nothing.
static int NQ_;static void pl_hook(void){}static void pl_hook2(u128 ze,u128*h,u128*u){}
#include "protocol.h"
static int cmp(const void*a,const void*b){u64 x=*(u64*)a,y=*(u64*)b;return x<y?-1:x>y;}
static u8 AL pf[1<<18];static long len;
static int P(void){for(int i=0;i<8;i++)seed[i]=rn();isP=1;return run(pf,&len);}static int Vf(void){isP=0;return run(pf,&len);}
static int chk(void){int e=0;for(int q=0;q<NI;q++){int I=perm[q];if(SEG(I))continue;u64*o=out[I+(C>1?4*KI:0)],s=in[I][25],x=0;if(C>1)for(int l=0;l<25;l++)x|=out[I][l]^in[I+4*KI][l];if(par[q]==NI)x|=o[0]^(u64)pub[0][q]|o[1]^(u64)(pub[0][q]>>64)|o[2]^(u64)pub[1][q]|o[3]^(u64)(pub[1][q]>>64);else{u64*p=in[perm[par[q]]];for(int l=0;l<4;l++){u64 y=p[l];for(int k=0;k<4;k++)y^=(p[l]^p[4*k+4+l])&-(s>>k&1);x|=y^o[l];}}x|=s&s-1|s>>4;for(int l=20;l<25;l++)x|=in[I][l]^(l>20?0:TAG);if(C>1)x|=in[I+4*KI][25];e|=x!=0;}return e;}
#include "tests.h"
static double ms_(void){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1e3+t.tv_nsec*1e-6;}
extern char __bss_start,_end;int main(int c,char**v){double m0=ms_();u64 c0=__rdtsc();{long s=((long)&__bss_start+(1<<21)-1)>>21<<21;madvise((void*)s,((long)&_end-s)>>21<<21,MADV_HUGEPAGE);}int a[20]={0};for(int i=1;i<c;i++)a[i]=atoi(v[i]);R4=a[1];GG=a[2];J=a[3];C=a[4];int n=a[5];tq=a[6];int s=a[7],rho=a[8],g=a[9],mu=a[10],T=a[11],xc=a[12],reps=a[14],nt=a[15];gb64=a[13];CL_=18;
 KI=27*R4;NI=8*GG*KI;NA=7+__builtin_ctz(GG);for(int i=0;i<32;i++)rad[i]=i<3?3:i==3?R4:2;ND=C>1?13:11;GB=a[16]?a[16]:1;NB=NI/GB;if(a[17])LVE=a[17],NB=LVE*8*GG/GB;NT=GB*ND;kd=NB+xc;for(int d=0;d<J;d++)for(int j=0;j<8;j++)rc[d][j]=RCc[24-J*C+d+(C>1&&j>3?J:0)];
 fields2();frs();ly_setup(R4,GG,J);if(a[17])ly_live(LVE);for(int i=0;i<NA;i++)ord[i]=i;layout();gen();dry=1;NC=NT+3;Rp=1;P();dry=0;int q0=(PD>>16)+2*GB-2;NP+=2*GB-2;PD&=65535;layout();Rp=1;while(q0+2*(Rp-1)>Rp*(kd-1))Rp++;NQ_=q0+2*(Rp-1);NP+=2*(Rp-1)+3;NC=NT+Rp+2;if(q0<=(Rp-1)*(kd-1))abort();
 for(int i=0;i<NQ_;i++){int q=i/(kd-1),y=i%(kd-1);ps[i]=q<Rp-1?y+(y>=NB):y<xc?NB+y:y-xc+1;}
 for(int i=0;i<NI;i++)if(!SEG(perm[i]))sgm[i/4]|=3<<i%4*2;
 pl_setup(n,kd,tq,NC,s,rho,g,mu);pl_T=T;pl_bind=0;gen();static u64 tt[4096],mn[16];memset(mn,255,128);double m1=ms_();u64 f0=__rdtsc();P();if(C<2?sbad:chk())abort();f0=__rdtsc()-f0;if(!reps){fprintf(stderr,"ms setup %.3f first %.3f\n",m1-m0,ms_()-m1);return 0;}
 for(int k=0;k<reps;k++){memset(tm_,0,128);u64 t=__rdtsc();P();int e=C<2?sbad:chk();tt[k]=__rdtsc()-t;if(e)abort();for(int i=0;i<16;i++)if(tm_[i]<mn[i])mn[i]=tm_[i];}qsort(tt,reps,8,cmp);u64 tv[21];int r=0,nv=reps<21?reps:21;for(int i=0;i<nv;i++){u64 t=__rdtsc();r|=Vf();tv[i]=__rdtsc()-t;}qsort(tv,nv,8,cmp);u64 t=tv[nv/2];double per=(ms_()-m0)/(__rdtsc()-c0);
 printf("calls %d rounds %d (J=%d,C=%d) NC=%d Rp=%d kd=%d n=%d t=%d | ver=%d | %ld B (iop %d) coins %d\n",NB*GB/C,J*C,J,C,NC,Rp,kd,n,tq,r,len,16*NP,rounds);fflush(stdout);fprintf(stderr,"ms prove min %.3f median %.3f verify min %.2f median %.2f\n",tt[0]*per,tt[reps/2]*per,tv[0]*per,t*per);fprintf(stderr,"kilocycles min %lu med %lu first %lu | trace %lu lay %lu commit %lu glue %lu core %lu end %lu conv %lu ring %lu fold %lu merge %lu open %lu | verify %.1fM\n",tt[0]/1000,tt[reps/2]/1000,f0/1000,mn[0]/1000,mn[1]/1000,mn[2]/1000,mn[3]/1000,mn[4]/1000,mn[5]/1000,mn[6]/1000,mn[7]/1000,mn[8]/1000,mn[9]/1000,mn[10]/1000,t/1e6);
 if(!strcmp(v[15],"cheat"))return adv(900);if(nt<0)return zk(-nt);if(!nt)return 0;int h=0,x[8]={0};for(int k=0;k<nt;k++){gen();P();h+=!Vf();
  long b=rn()%len;pf[b]^=1<<k%8;x[0]+=!Vf();pf[b]^=1<<k%8;b=rn()%(16*NP);pf[b]^=1<<k%8;x[0]+=!Vf();pf[b]^=1<<k%8;len++;x[0]+=!Vf();len--;
  int q;do q=rn()%NI;while(par[q]<NI||SEG(perm[q]));pub[k&1][q]^=(K)1<<rn()%128;x[1]+=!Vf();P();x[2]+=!Vf();gen();
  int I=perm[rn()%(NB*GB)],l=rn()%(C>1?25:20);in[I][l]^=1ULL<<rn()%64;P();x[3]+=!Vf();gen();
  do q=rn()%NI;while(par[q]==NI||SEG(perm[q]));in[perm[q]][25]^=1<<rn()%4;P();x[4]+=!Vf();x[7]+=C<2&&!sbad;gen();
  // two-hot selector made consistent: slot0+slot1+slot2=digest, rest of chain recomputed
  {do q=rn()%NI;while(chd[q]==NI||par[q]<NI||SEG(perm[q]));u64*p=in[perm[q]],*e=in[perm[chd[q]]]+25,t[25];int sl=*e?__builtin_ctz(*e)+1:0;for(int l=0;l<4;l++){u64 d=p[4*sl+l];p[4*sl+l]=rn();p[l]=d^p[4+l]^p[8+l];}*e=3;memcpy(t,p,200);for(int g=0;g<C;g++){if(g)memcpy(in[perm[q]+4*KI],t,200);for(int r=0;r<J;r++)kround(t,rc[r][4*g]);}pub[0][q]=t[0]|(K)t[1]<<64;pub[1][q]=t[2]|(K)t[3]<<64;P();x[5]+=!Vf();gen();}
  cheat_at=rn()%NP;cheat_d=rn()|1;P();cheat_at=-1;x[6]+=!Vf();}
 printf("self-check missed %d; ",x[7]);printf("honest %d/%d; accepted: proof flips and a longer proof %d/%d, other x %d, false x proved %d, input/checkpoint/fixed bit %d, selector %d, two-hot %d, lie in one message %d (of %d)\n",h,nt,x[0],3*nt,x[1],x[2],x[3],x[4],x[5],x[6],nt);}
