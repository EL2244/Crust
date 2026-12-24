// arithmetic: n = 2048, q = 2^32 - 12287; exact NTT in doubles, VL polynomials side by side; ChaCha20; sampler
#define _GNU_SOURCE
#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <sys/mman.h>
typedef uint8_t u8; typedef int8_t i8; typedef int16_t i16; typedef uint16_t u16; typedef int32_t i32; typedef uint32_t u32; typedef uint64_t u64; typedef int64_t i64;
#define N 2048
#define Q 4294955009LL
#if defined(__AVX512F__) && !defined(NO512)
#define VL 8
typedef __m512d vd;
#define FMA _mm512_fmadd_pd
#define FMS _mm512_fmsub_pd
#define FNM _mm512_fnmadd_pd
#define S1 _mm512_set1_pd
typedef __m256i vi_;
#define D2I(x) ((vi)_mm512_cvtpd_epi32(x))
#define I2D(x) _mm512_cvtepi32_pd((vi_)(x))
#else
#define VL 4
typedef __m256d vd;
#define FMA _mm256_fmadd_pd
#define FMS _mm256_fmsub_pd
#define FNM _mm256_fnmadd_pd
#define S1 _mm256_set1_pd
typedef __m128i vi_;
#define D2I(x) ((vi)_mm256_cvtpd_epi32(x))
#define I2D(x) _mm256_cvtepi32_pd((vi_)(x))
#endif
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
#define MG 6755399441055744.0
IL vd mw(vd x,double w,double wq){vd W=S1(w),h=x*W,l=FMS(x,W,h),t=FMA(x,S1(wq),S1(MG))-S1(MG);return FNM(t,S1((double)Q),h)+l;}
IL vd mv(vd x,vd y){vd h=x*y,l=FMS(x,y,h),t=FMA(h,S1(1.0/Q),S1(MG))-S1(MG);return FNM(t,S1((double)Q),h)+l;}
IL vd rd(vd x){vd t=FMA(x,S1(1.0/Q),S1(MG))-S1(MG);return FNM(t,S1((double)Q),x);}
static u64 pw(u64 b,u64 e){u64 r=1;for(b%=Q;e;e>>=1,b=(unsigned __int128)b*b%Q)if(e&1)r=(unsigned __int128)r*b%Q;return r;}
IL i64 ce(i64 x){x%=Q;if(x<0)x+=Q;return x>Q/2?x-Q:x;}
static double TW[N][2],TI[N][2],NI[2];static int EX[N],PS[2*N],P5[N/2],LG[N]; // slot i = value at psi^EX[i]; LG = log5 | sign<<10
static void init(){u64 g=2,psi;for(;;g++){psi=pw(g,(Q-1)/(2*N));if(pw(psi,N)==Q-1)break;}
 for(int i=0;i<N;i++){int r=0;for(int b=0;b<11;b++)r|=(i>>b&1)<<(10-b);TW[i][0]=ce(pw(psi,r));TW[i][1]=TW[i][0]/Q;TI[i][0]=ce(pw(psi,2*N-r));TI[i][1]=TI[i][0]/Q;EX[i]=2*r+1;PS[2*r+1]=i;}
 NI[0]=ce(pw(N,Q-2));NI[1]=NI[0]/Q;for(int j=0,e=1;j<N/2;j++,e=e*5%(2*N)){P5[j]=e;LG[PS[e]]=j;LG[PS[2*N-e]]=j|1024;}}
#define BF(x,y,k) {vd t=mw(y,TW[k][0],TW[k][1]);y=x-t;x=x+t;}
#define BI(x,y,k) {vd t=x-y;x=x+y;y=mw(t,TI[k][0],TI[k][1]);}
IL void f4(vd*a,int h,int k){for(int j=0;j<h;j++){vd x0=a[j],x1=a[j+h],x2=a[j+2*h],x3=a[j+3*h];BF(x0,x2,k)BF(x1,x3,k)BF(x0,x1,2*k)BF(x2,x3,2*k+1)a[j]=x0;a[j+h]=x1;a[j+2*h]=x2;a[j+3*h]=x3;}}
IL void g4(vd*a,int h,int k){for(int j=0;j<h;j++){vd x0=a[j],x1=a[j+h],x2=a[j+2*h],x3=a[j+3*h];BI(x0,x1,2*k)BI(x2,x3,2*k+1)BI(x0,x2,k)BI(x1,x3,k)a[j]=x0;a[j+h]=x1;a[j+2*h]=x2;a[j+3*h]=x3;}}
static void ntt(vd*a){for(int j=0;j<256;j++){vd x0=a[j],x1=a[j+256],x2=a[j+512],x3=a[j+768],x4=a[j+1024],x5=a[j+1280],x6=a[j+1536],x7=a[j+1792];
  BF(x0,x4,1)BF(x1,x5,1)BF(x2,x6,1)BF(x3,x7,1)BF(x0,x2,2)BF(x1,x3,2)BF(x4,x6,3)BF(x5,x7,3)BF(x0,x1,4)BF(x2,x3,5)BF(x4,x5,6)BF(x6,x7,7)
  a[j]=x0;a[j+256]=x1;a[j+512]=x2;a[j+768]=x3;a[j+1024]=x4;a[j+1280]=x5;a[j+1536]=x6;a[j+1792]=x7;}
 for(int b=0;b<8;b++){vd*p=a+256*b;int k=8+b;f4(p,64,k);for(int i=0;i<4;i++)f4(p+64*i,16,4*k+i);for(int i=0;i<16;i++)f4(p+16*i,4,16*k+i);for(int i=0;i<64;i++)f4(p+4*i,1,64*k+i);}}
static void intt(vd*a){ // input |x| < 2^36, output centred
 for(int b=0;b<8;b++){vd*p=a+256*b;int k=8+b;for(int i=0;i<64;i++)g4(p+4*i,1,64*k+i);for(int i=0;i<16;i++)g4(p+16*i,4,16*k+i);for(int i=0;i<4;i++)g4(p+64*i,16,4*k+i);g4(p,64,k);}
 for(int j=0;j<256;j++){vd x0=a[j],x1=a[j+256],x2=a[j+512],x3=a[j+768],x4=a[j+1024],x5=a[j+1280],x6=a[j+1536],x7=a[j+1792];
  BI(x0,x1,4)BI(x2,x3,5)BI(x4,x5,6)BI(x6,x7,7)BI(x0,x2,2)BI(x1,x3,2)BI(x4,x6,3)BI(x5,x7,3)BI(x0,x4,1)BI(x1,x5,1)BI(x2,x6,1)BI(x3,x7,1)
#define SN(x) mw(x,NI[0],NI[1])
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
static void uni(i32*o,const u32*k,u32 t0,u32 t1){u32 b[N+256];xof(b,sizeof b,k,t0,t1,0);int s=N;for(int i=0;i<N;i++){u32 x=b[i];while(x>=Q)x=b[s++];o[i]=x>Q/2?(i64)x-Q:x;}} // public
static u64 CD[4];static void gini(){long double z=1,c=0;for(int i=1;i<8;i++)z+=2*expl(-2.0L*i*i);for(int i=0;i<4;i++){c+=(i?2:1)*expl(-2.0L*i*i)/z;CD[i]=(u64)(c*9223372036854775808.0L);}}
static void gau(i8*o,const u32*k,u32 t0,u32 t1){u64 b[N];xof(b,sizeof b,k,t0,t1,1);for(int i=0;i<N;i++){u64 x=b[i]>>1;int m=(x>=CD[0])+(x>=CD[1])+(x>=CD[2])+(x>=CD[3]),s=-(int)(b[i]&1);o[i]=(m^s)-s;}} // width sqrt(pi/2), cut at 4 (2^-72)
