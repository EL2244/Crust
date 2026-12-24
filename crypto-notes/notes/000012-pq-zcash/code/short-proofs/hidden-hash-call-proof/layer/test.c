// Layer kernel against a scalar evaluation. Arguments: R4 G J reps [live]
#include "../../../shared/simd/primitives.h"
void sx_sha(uint32_t*s,const void*d){}
static void*pl_al(long n){n=n+4095&~4095L;return memset(aligned_alloc(4096,n),0,n);}
#include "core.h"
static u128 rn(){u128 r=0;for(int i=0;i<5;i++)r=r<<28^rand();return r;}
static u128 vv,TA[32],pre[64];static int pc;u128 ly_round(const u128*h,int n,int ax){u128 r=pre[pc++&63],x=r,t=TA[ax];if(t)for(int i=0;i<n;i++){vv^=km(x^(i==3?km(t,t):t),h[i]);x=km(x,r);}return r;}
static u64 rol(u64 a,int r){return r?a<<r|a>>(64-r):a;}
static void lin(const u64*s,u64*b){u64 c[5]={0};for(int w=0;w<25;w++)c[w%5]^=s[w];for(int w=0;w<25;w++)b[LPI(w)]=rol(s[w]^c[(w+4)%5]^rol(c[(w+1)%5],1),ly_RO[w]);}
static u128 wi(const u128*t,int I){int i=I%ly_k,c=I/ly_k;u128 w=1;for(int a=0;a<4;a++,i/=3)w=ly_mu(w,i%3==0?1^t[a]:i%3==1?t[a]:t[a]^ly_sq(t[a]));for(int a=0;a<3+ly_lg;a++)w=ly_mu(w,t[4+a]^!(c>>a&1));return w;}
static int cmp(const void*a,const void*b){return *(u64*)a<*(u64*)b?-1:*(u64*)a>*(u64*)b;}
int main(int c,char**a){if(c<5)return fputs("usage: test-layer R4 G J reps [live]\n",stderr),2;int R=atoi(a[1]),g=atoi(a[2]),J=atoi(a[3]),reps=atoi(a[4]);if(J<1||J>24||reps<1||reps>512)return fputs("needs 1 to 24 rounds and 1 to 512 reps\n",stderr),2;ly_setup(R,g,J);if(c>5)ly_live(atoi(a[5]));int NI=8*g*ly_k,ni=7+ly_lg;u64*in=malloc(NI*256),*out=calloc(1,NI*200+64),*S0=malloc(NI*200L*(J+1)),*S=S0,rc[24][8];for(int i=0;i<NI*32;i++)in[i]=i/32%ly_k<ly_kl?rn():0;for(int i=0;i<192;i++)rc[0][i]=rn();
 ly_trace(in,32,rc,out);for(int I=0;I<NI;I++)memcpy(S+25*I,in+32*I,200);int bad=0;static u128 AL Sh[1600],Sn[1600];u128 tau[32],u[25],t,r[32],b[25],o,zp[64];
 for(int d=0;d<J;d++,S+=25*NI)for(int I=0;I<NI;I++){u64 B[25],*N=S+25*NI;lin(S+25*I,B);for(int w=0;w<25;w++)N[25*I+w]=B[w]^(~B[w/5*5+(w+1)%5]&B[w/5*5+(w+2)%5]);if(I%ly_k<ly_kl)N[25*I]^=rc[d][I/ly_k%8];}bad+=!!memcmp(S,out,NI*200);
 // Layer 1 takes t = x (the integer 2), as the protocol's top layer does. The other layers take a random t.
 for(int d=J-1;d>=0;d--){S-=25*NI;for(int i=0;i<64;i++)pre[i]=rn();for(int i=0;i<ni;i++)TA[i]=tau[i]=rn();for(int i=0;i<25;i++)u[i]=rn();t=d==1?2:rn();zp[0]=1;u128 sc=1,v=0;for(int i=1;i<64;i++)sc^=zp[i]=km(zp[i-1],t);for(int i=0;i<6;i++)TA[ni+i]=km(zp[1<<i],ly_inv(1^zp[1<<i]));
  u64*N=malloc(NI*200);for(int I=0;I<NI;I++){u64 B[25];lin(S+25*I,B);u128 s=0;for(int w=0;w<25;w++){u64 x=N[25*I+w]=B[w]^(~B[w/5*5+(w+1)%5]&B[w/5*5+(w+2)%5]);u128 y=0;for(;x;x&=x-1)y^=zp[__builtin_ctzll(x)];s^=ly_mu(y,u[w]);}v^=ly_mu(s,wi(tau,I));N[25*I]^=rc[d][I/ly_k%8];}
  vv=v;pc=0;u128 f=ly_core(d,tau,u,t,v,r,b,Sh,&o),y=0;for(int w=0;w<25;w++){u128 p=b[w/5*5+(w+1)%5],q=b[w/5*5+(w+2)%5];y^=km(u[w],km(o,b[w]^q)^km(p,q));}y=km(y,sc);
  memset(Sn,0,sizeof Sn);u128 bn[25]={0},ez[64];ly_eq(ez,r+ni,6);for(int I=0;I<NI;I++){u128 w=wi(r,I);u64 B[25];lin(S+25*I,B);for(int l=0;l<25;l++){u128 s=0;for(u64 x=S[25*I+l];x;x&=x-1)Sn[64*l+__builtin_ctzll(x)]^=w;for(u64 x=B[l];x;x&=x-1)s^=ez[__builtin_ctzll(x)];bn[l]^=ly_mu(s,w);}}
  int e=(f!=vv)|(f!=y)<<1|!!memcmp(Sh,Sn,25600)<<2|!!memcmp(b,bn,400)<<3;if(e)printf("layer %d err %d\n",d,e);bad+=!!e;free(N);}
 printf("R4=%d G=%d J=%d bad=%d np=%d\n",R,g,J,bad,ly_np);memset(TA,0,sizeof TA);static u64 tt[11][512];
 for(int k=0;k<reps;k++){memset(ly_tm,0,80);u64 t0=__rdtsc();ly_trace(in,32,rc,out);tt[8][k]=__rdtsc()-t0;for(int d=J-1;d>=0;d--)ly_core(d,tau,u,pre[d],0,r,b,Sh,&o);tt[9][k]=__rdtsc()-t0;for(int i=0;i<8;i++)tt[i][k]=ly_tm[i];tt[10][k]=ly_tm[8];}
 const char*nm[11]={"basis","head","back","rounds+mats","fold","inst","Sh","z","trace","TOTAL","(inv)"};for(int i=0;i<11;i++){qsort(tt[i],reps,8,cmp);fprintf(stderr,"%s %.1f/%.1f ",nm[i],tt[i][0]/1e3/J,tt[i][reps/2]/1e3/J);}fputs("kilocycles per layer min/med\n",stderr);}
