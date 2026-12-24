// ring arithmetic at n = 2048 and a 53-bit prime: NTT on 64-bit lanes, quotients by doubles; ChaCha20; samplers.  The including file defines Q, the error weight exp(-x^2 EA/EB), its table length EL <= 412 and CT, the entries read on the fast path
#define _GNU_SOURCE
#ifdef __x86_64__
#include <immintrin.h>
#endif
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <sys/mman.h>
typedef uint8_t u8; typedef int8_t i8; typedef int16_t i16; typedef uint16_t u16; typedef int32_t i32; typedef uint32_t u32; typedef uint64_t u64; typedef int64_t i64;
#define N 2048
#if defined(__AVX512DQ__) && !defined(NO512)
#define VL 8
#define RN(x) ((vd)_mm512_cvtpd_epi64(x))
#define M32(t,c) ((vd)_mm512_mul_epi32((__m512i)(t),_mm512_set1_epi64(c)))
#else
#ifndef VL
#define VL 4 // clients: any of 1, 2, 4
#endif
#define RN(x) __builtin_convertvector(x,vd)
#define M32(t,c) ((t)*(c))
#endif
typedef i64 vd __attribute__((vector_size(8*VL)));typedef u64 vu __attribute__((vector_size(8*VL)));typedef double vf __attribute__((vector_size(8*VL)));
#define S1(x) ((vd){0}+(i64)(x))
#define I2D(x) __builtin_convertvector(x,vd)
#define CF(x) __builtin_convertvector(x,vf)
typedef i32 vi __attribute__((vector_size(4*VL)));
typedef i32 viu __attribute__((vector_size(4*VL),aligned(4)));
#define IL static inline __attribute__((always_inline))
static double now(){struct timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec+1e-9*t.tv_nsec;}
#include <pthread.h>
static pthread_mutex_t PM=PTHREAD_MUTEX_INITIALIZER;
#define LK pthread_mutex_lock(&PM)
#define UL pthread_mutex_unlock(&PM)
static struct{void*p;size_t n;int f;}PL[1<<16];static int PN; // pool: freed blocks are kept, so timed code meets no page faults
static void*al(size_t n){size_t g=n<(1<<20)?4096:2<<20;n=(n+g-1)&~(g-1);LK;for(int i=0;i<PN;i++)if(PL[i].f&&PL[i].n==n){PL[i].f=0;UL;return PL[i].p;}UL;
 void*p=aligned_alloc(g,n);if(!p||PN==1<<16){puts("oom");exit(1);}if(g>4096)madvise(p,n,MADV_HUGEPAGE);memset(p,0,n);LK;PL[PN].p=p;PL[PN].n=n;PL[PN++].f=0;UL;return p;}
static void fr(void*p){LK;for(int i=0;i<PN;i++)if(PL[i].p==p){PL[i].f=1;UL;return;}UL;free(p);}
static void trim(){LK;int k=0;for(int i=0;i<PN;i++)if(PL[i].f)free(PL[i].p);else PL[k++]=PL[i];PN=k;UL;}
static struct{int T,n,i;void(*f)(void*,int);void*a;pthread_barrier_t b;}PF; // lasting workers; the count is fixed at the first call with T > 1
static void*pw_(void*x){do{if(x)pthread_barrier_wait(&PF.b);for(int i;(i=__sync_fetch_and_add(&PF.i,1))<PF.n;)PF.f(PF.a,i);pthread_barrier_wait(&PF.b);}while(x);return 0;}
static void pfor(int T,int n,void(*f)(void*,int),void*a){if(T<2){for(int i=0;i<n;i++)f(a,i);return;}if(!PF.T){PF.T=T;pthread_barrier_init(&PF.b,0,T);pthread_t t;for(int i=1;i<T;i++)pthread_create(&t,0,pw_,&PF);}PF.n=n;PF.i=0;PF.f=f;PF.a=a;pthread_barrier_wait(&PF.b);pw_(0);}
IL void mxa(double*m,double x){LK;if(x>*m)*m=x;UL;}
#define free fr
static u64 rs=88172645463325252ULL; IL u64 rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs*0x2545F4914F6CDD1DULL;} // test data only
static void rb(void*p,size_t n){u8*q=p;for(;n>=8;n-=8,q+=8){u64 x=rnd();memcpy(q,&x,8);}while(n--)*q++=rnd()>>32;}
// with |x| = c q: |mw| <= (1 + 1.5c)q, |mv| <= (1 + 4 cx cy)q, |rd| <= q/2 + 2^36 (exact as a double), all below 1,024 q; cn: the centred residue
IL vd mw(vd x,double w,double wq){vd t=RN(CF(x)*wq);return(vd)((vu)x*(u64)(i64)w-(vu)t*(u64)Q);}
IL vd mv(vd x,vd y){vd t=RN(CF(x)*CF(y)*(1./Q));return(vd)((vu)x*(vu)y-(vu)t*(u64)Q);}
IL vd rd(vd x){vd t=x+(1LL<<52)>>53;return((vd)((vu)x<<11)>>11)+M32(t,(1LL<<53)-Q);}
IL vd cn(vd x){x=rd(x);return x-((x>Q/2)&Q)+((x<-Q/2)&Q);}
static u64 pw(u64 b,u64 e){u64 r=1;for(b%=Q;e;e>>=1,b=(unsigned __int128)b*b%Q)if(e&1)r=(unsigned __int128)r*b%Q;return r;}
IL i64 ce(i64 x){x%=Q;if(x<0)x+=Q;return x>Q/2?x-Q:x;}
static double TW[N][2],TI[N][2],NI[2];static int EX[N],PS[2*N],P5[N/2],LG[N]; // slot i = value at psi^EX[i]; LG = log5 | sign<<10
static void init(){u64 g=2,psi;for(;;g++){psi=pw(g,(Q-1)/(2*N));if(pw(psi,N)==Q-1)break;}
 for(int i=0;i<N;i++){int r=0;for(int b=0;b<11;b++)r|=(i>>b&1)<<(10-b);TW[i][0]=ce(pw(psi,r));TW[i][1]=TW[i][0]/Q;TI[i][0]=ce(pw(psi,2*N-r));TI[i][1]=TI[i][0]/Q;EX[i]=2*r+1;PS[2*r+1]=i;}
 NI[0]=ce(pw(N,Q-2));NI[1]=NI[0]/Q;for(int j=0,e=1;j<N/2;j++,e=e*5%(2*N)){P5[j]=e;LG[PS[e]]=j;LG[PS[2*N-e]]=j|1024;}}
#define BF(x,y,k) {vd t=mw(y,TW[k][0],TW[k][1]);y=x-t;x=x+t;}
#define BI(x,y,k) {vd t=x-y;x=x+y;y=mw(t,TI[k][0],TI[k][1]);}
IL void f4(vd*a,int h,int k){for(int j=0;j<h;j++){vd x0=a[j],x1=a[j+h],x2=a[j+2*h],x3=a[j+3*h];if(h==16||h==1)x0=rd(x0),x1=rd(x1),x2=rd(x2),x3=rd(x3);BF(x0,x2,k)BF(x1,x3,k)BF(x0,x1,2*k)BF(x2,x3,2*k+1)a[j]=x0;a[j+h]=x1;a[j+2*h]=x2;a[j+3*h]=x3;}}
IL void g4(vd*a,int h,int k){for(int j=0;j<h;j++){vd x0=a[j],x1=a[j+h],x2=a[j+2*h],x3=a[j+3*h];BI(x0,x1,2*k)BI(x2,x3,2*k+1)BI(x0,x2,k)BI(x1,x3,k)if(h==4||h==64)x0=rd(x0),x1=rd(x1),x2=rd(x2),x3=rd(x3);a[j]=x0;a[j+h]=x1;a[j+2*h]=x2;a[j+3*h]=x3;}}
static void ntt(vd*a){ // input |x| <= q, output < 7q
 for(int j=0;j<256;j++){vd x0=a[j],x1=a[j+256],x2=a[j+512],x3=a[j+768],x4=a[j+1024],x5=a[j+1280],x6=a[j+1536],x7=a[j+1792];
  BF(x0,x4,1)BF(x1,x5,1)BF(x2,x6,1)BF(x3,x7,1)BF(x0,x2,2)BF(x1,x3,2)BF(x4,x6,3)BF(x5,x7,3)BF(x0,x1,4)BF(x2,x3,5)BF(x4,x5,6)BF(x6,x7,7)
  a[j]=x0;a[j+256]=x1;a[j+512]=x2;a[j+768]=x3;a[j+1024]=x4;a[j+1280]=x5;a[j+1536]=x6;a[j+1792]=x7;}
 for(int b=0;b<8;b++){vd*p=a+256*b;int k=8+b;f4(p,64,k);for(int i=0;i<4;i++)f4(p+64*i,16,4*k+i);for(int i=0;i<16;i++)f4(p+16*i,4,16*k+i);for(int i=0;i<64;i++)f4(p+4*i,1,64*k+i);}}
static void intt(vd*a){ // input |x| <= 3q, output the centred residue
 for(int b=0;b<8;b++){vd*p=a+256*b;int k=8+b;for(int i=0;i<64;i++)g4(p+4*i,1,64*k+i);for(int i=0;i<16;i++)g4(p+16*i,4,16*k+i);for(int i=0;i<4;i++)g4(p+64*i,16,4*k+i);g4(p,64,k);}
 for(int j=0;j<256;j++){vd x0=a[j],x1=a[j+256],x2=a[j+512],x3=a[j+768],x4=a[j+1024],x5=a[j+1280],x6=a[j+1536],x7=a[j+1792];
  BI(x0,x1,4)BI(x2,x3,5)BI(x4,x5,6)BI(x6,x7,7)BI(x0,x2,2)BI(x1,x3,2)BI(x4,x6,3)BI(x5,x7,3)BI(x0,x4,1)BI(x1,x5,1)BI(x2,x6,1)BI(x3,x7,1)
#define SN(x) cn(mw(x,NI[0],NI[1]))
  a[j]=SN(x0);a[j+256]=SN(x1);a[j+512]=SN(x2);a[j+768]=SN(x3);a[j+1024]=SN(x4);a[j+1280]=SN(x5);a[j+1536]=SN(x6);a[j+1792]=SN(x7);}}
// ChaCha20, 16 blocks a call, words in lane order (a fixed permutation of the stream)
typedef u32 vx __attribute__((vector_size(64)));
#define RL(x,n) (((x)<<(n))|((x)>>(32-(n))))
#define QR(a,b,c,d) a+=b;d^=a;d=RL(d,16);c+=d;b^=c;b=RL(b,12);a+=b;d^=a;d=RL(d,8);c+=d;b^=c;b=RL(b,7);
static void xof(void*o,size_t n,const u32*k,u32 t0,u32 t1,u32 t2){static const u32 C[4]={0x61707865,0x3320646e,0x79622d32,0x6b206574};vx s[16],x[16],z={0};
 for(int i=0;i<4;i++)s[i]=z+C[i];for(int i=0;i<8;i++)s[4+i]=z+k[i];s[12]=(vx){0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15};s[13]=z+t0;s[14]=z+t1;s[15]=z+t2;
 for(u8*p=o;n;s[12]+=16){for(int i=0;i<16;i++)x[i]=s[i];
  for(int r=0;r<10;r++){QR(x[0],x[4],x[8],x[12])QR(x[1],x[5],x[9],x[13])QR(x[2],x[6],x[10],x[14])QR(x[3],x[7],x[11],x[15])QR(x[0],x[5],x[10],x[15])QR(x[1],x[6],x[11],x[12])QR(x[2],x[7],x[8],x[13])QR(x[3],x[4],x[9],x[14])}
  for(int i=0;i<16;i++)x[i]+=s[i];size_t m=n<1024?n:1024;memcpy(p,x,m);p+=m;n-=m;}}
static void uni(double*o,const u32*k,u32 t0,u32 t1){u64 b[N+128];xof(b,sizeof b,k,t0,t1,0);int s=N;for(int i=0;i<N;i++){u64 x=b[i]>>11;while(x>=Q)x=b[s++]>>11;o[i]=x>Q/2?(i64)x-Q:(i64)x;}} // public
// high-precision samplers.  Errors: weight exp(-x^2 EA/EB).  Flood: x = K y + u, y of weight exp(-y^2/128), kept with exp(-u(u + 2Ky)/128K^2): D_Z of sd 8K.
// 63 bits decide; a tie (2^-55 a draw) or a near miss (2^-39) is settled with 224 bits.  Error < 2^-180 a draw (cut at 16 sd)
#define CF_ 76
typedef struct{u32 w[8];}Fx; // w[7] is the integer part
static Fx fxm(Fx a,Fx b){u32 t[16]={0};for(int i=0;i<8;i++){u64 c=0;for(int j=0;j<8;j++)c+=(u64)a.w[i]*b.w[j]+t[i+j],t[i+j]=c,c>>=32;t[i+8]=c;}memcpy(a.w,t+7,32);return a;}
static Fx fxa(Fx a,Fx b,int s){i64 c=0;for(int i=0;i<8;i++)c+=a.w[i]+s*(i64)b.w[i],a.w[i]=c,c>>=32;return a;}
static Fx fxq(unsigned __int128 n,unsigned __int128 d){Fx a;for(int i=7;i>=0;i--)a.w[i]=n/d,n=n%d<<32;return a;} // d < 2^96
static int fxl(Fx a,Fx b){return fxa(a,b,-1).w[7]>>31;}
static Fx fxe(Fx a){Fx r=fxq(1,1),t=r;for(int i=1;i<90;i++)t=fxm(fxm(t,a),fxq(1,i)),r=fxa(r,t,i&1?-1:1);return r;} // exp(-a), a < 4
static Fx TB[2][412];static u64 CD[2][CT];static long SLOW;static int FRC; // cumulative tables; FRC forces the slow paths (tests)
static void gini(){for(int h=0;h<2;h++){int n=h?130:EL;Fx g=fxe(h?fxq(1,128):fxq(EA,EB)),r=fxq(1,1),s=g,c={0},v;for(int i=0;i<n;i++){c=fxa(c,r,1);if(i&&!h)c=fxa(c,r,1);TB[h][i]=c;r=fxm(r,s);s=fxm(fxm(s,g),g);}
  v=fxq(1,c.w[7]+1);for(int i=0;i<12;i++)v=fxm(v,fxa(fxq(2,1),fxm(c,v),-1));for(int i=0;i<n;i++){Fx x=TB[h][i]=i<n-1?fxm(TB[h][i],v):fxq(1,1);if(i<CT)CD[h][i]=((u64)x.w[6]<<32|x.w[5])>>1;}}}
static Fx more(u64 hi,int lo,const u32*k,u32 t0,u32 t1,u32 i){Fx r;xof(r.w,32,k,t0,t1,i);r.w[7]=0;r.w[6]=hi>>32;r.w[5]=hi|r.w[5]&lo;SLOW++;return r;} // the coin's further bits
IL void cdt(i64*m,const u64*b,int h,int n,const u32*k,u32 t0,u32 t1,int o){u64 e=FRC;i64 z[32]={0};for(int j=0;j<n;j++)for(int l=0;l<32;l++)z[l]+=(i64)(b[l]>>1)>=(i64)CD[h][j],m[l]+=(i64)(b[l]>>1)>(i64)CD[h][j];for(int l=0;l<32;l++)e|=z[l]^m[l];
 if(e)for(int l=0;l<32;l++)if(z[l]!=m[l]||FRC){Fx r=more(b[l]&~1ULL,1,k,t0,t1,(h+1<<16|o+l)<<3|4);for(m[l]=0;!fxl(r,TB[h][m[l]]);)m[l]++;}}
static void gau(i16*o,const u32*k,u32 t0,u32 t1){u64 b[N];xof(b,sizeof b,k,t0,t1,1);for(int i=0;i<N;i+=32){i64 m[32]={0};cdt(m,b+i,0,CT,k,t0,t1,i);for(int l=0;l<32;l++){int s=-(int)(b[i+l]&1);o[i+l]=(m[l]^s)-s;}}}
static void flood(i64*o,double sd,const u32*k,u32 t0,u32 t1){enum{M=2304};u64 b[3*M],m=ceil(sd*0x1p-29);i64 K=m<<26,x[M+N];u32 th=(1ULL<<32)%m;double q=1/(1024.*K*K);int n=0; // sd is raised to a multiple of 2^29
 for(u32 r=0;n<N;r++){xof(b,sizeof b,k,t0,t1,r<<3|3);for(int i=0;i<M;i+=32){i64 y[32]={0},u[32],a[32],e=FRC;cdt(y,b+i,1,CF_,k,t0,t1+(r<<24),i);
   for(int l=0;l<32;l++){u64 w=b[M+i+l],h=(w>>32)*m;u[l]=h>>32<<26|w&(1<<26)-1;double z=-u[l]*(u[l]+2.*K*y[l])*q,p=1;for(int j=12;j;j--)p=1+p*z*(1./j);p*=p;p*=p;p*=p;z=(i64)(b[2*M+i+l]>>11)*0x1p-53-p;e|=fabs(z)<0x1p-40|y[l]>=CF_;a[l]=z<0&(u32)h>=th;}
   if(e)for(int l=0;l<32;l++)a[l]=(u32)((b[M+i+l]>>32)*m)>=th&&fxl(more(b[2*M+i+l],0,k,t0,t1+(r<<24),(3<<16|i+l)<<3|4),fxe(fxq((unsigned __int128)u[l]*(u[l]+2*K*y[l]),(unsigned __int128)K*K*128)));
   for(int l=0;l<32;l++){i64 v=K*y[l]+u[l],s=-(b[i+l]&1);x[n]=(v^s)-s;n+=a[l]&(v!=0|~s);}}}memcpy(o,x,8*N);} // -0 is refused; the trials' count is free of the outputs
static u8*put(u8*o,const u64*v,size_t n,int b){unsigned __int128 a=0;int c=0;for(size_t i=0;i<n;i++){a|=(unsigned __int128)v[i]<<c;for(c+=b;c>=8;c-=8)*o++=a,a>>=8;}if(c)*o++=a;return o;}
static const u8*get(const u8*o,u64*v,size_t n,int b){unsigned __int128 a=0;int c=0;for(size_t i=0;i<n;i++){for(;c<b;c+=8)a|=(unsigned __int128)*o++<<c;v[i]=(u64)a&(1ULL<<b)-1;a>>=b;c-=b;}return o;}
