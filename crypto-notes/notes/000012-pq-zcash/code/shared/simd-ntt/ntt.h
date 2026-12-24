// Negacyclic NTT on 30-bit primes with W = 4, 8 or 16 vector lanes (define W before inclusion).
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <immintrin.h>
#include <x86intrin.h>
typedef uint32_t u32; typedef uint64_t u64;
typedef u32 V __attribute__((vector_size(4*W)));
typedef u64 V64 __attribute__((vector_size(4*W)));
#if W==16
#define MUL(a,b) ((V64)_mm512_mul_epu32((__m512i)(a),(__m512i)(b)))
#define MIN(a,b) ((V)_mm512_min_epu32((__m512i)(a),(__m512i)(b)))
#define BL(e,o) ((V)_mm512_mask_blend_epi32(0xAAAA,(__m512i)(e),(__m512i)(o)))
#elif W==8
#define MUL(a,b) ((V64)_mm256_mul_epu32((__m256i)(a),(__m256i)(b)))
#define MIN(a,b) ((V)_mm256_min_epu32((__m256i)(a),(__m256i)(b)))
#define BL(e,o) ((V)_mm256_blend_epi32((__m256i)(e),(__m256i)(o),0xAA))
#else
#define MUL(a,b) ((V64)_mm_mul_epu32((__m128i)(a),(__m128i)(b)))
#define MIN(a,b) ((V)_mm_min_epu32((__m128i)(a),(__m128i)(b)))
#define BL(e,o) ((V)_mm_blend_epi16((__m128i)(e),(__m128i)(o),0xCC))
#endif
#define IN static inline __attribute__((always_inline))
IN V bc(u32 x){V z={0};return z+x;}
IN V mulhi(V a,V b){return BL(MUL(a,b)>>32,MUL((V64)a>>32,(V64)b>>32));}
IN V shoup(V a,V w,V ws,V q){return a*w-mulhi(a,ws)*q;} // [0,2q)
static u32 pw(u64 a,u64 e,u32 q){u64 r=1;a%=q;for(;e;e>>=1,a=a*a%q)if(e&1)r=r*a%q;return r;}
static int isp(u32 q){for(u32 d=3;(u64)d*d<=q;d+=2)if(q%d==0)return 0;return 1;}
static u32 sh(u32 w,u32 q){return ((u64)w<<32)/q;}
static void*al(size_t n){void*p=aligned_alloc(64,(n+63)/64*64);memset(p,0,n);return p;}
typedef struct{int n;u32 q,qinv,ni,nis;u32*z,*zs,*i,*is;V*tz,*ti;}P;
static void mk(P*p,int n,u32 q){p->n=n;p->q=q;int lg=__builtin_ctz(n);u32 g=0;
 for(u32 x=2;;x++){g=pw(x,(q-1)/(2*n),q);if(pw(g,n,q)==q-1)break;}
 u32 gi=pw(g,q-2,q);p->z=al(4*n);p->zs=al(4*n);p->i=al(4*n);p->is=al(4*n);
 for(int k=0;k<n;k++){int r=0;for(int b=0;b<lg;b++)if(k>>b&1)r|=1<<(lg-1-b);
  p->z[k]=pw(g,r,q);p->zs[k]=sh(p->z[k],q);p->i[k]=pw(gi,r,q);p->is[k]=sh(p->i[k],q);}
 p->ni=pw(n,q-2,q);p->nis=sh(p->ni,q);u32 iv=1;for(int k=0;k<5;k++)iv*=2-q*iv;p->qinv=iv;
 int nb=n/(W*W);p->tz=al(8*n);p->ti=al(8*n);
 for(int b=0;b<nb;b++)for(int m=1;m<W;m*=2)for(int j=0;j<m;j++)for(int l=0;l<W;l++){
  int k=(n/W+b*W+l)*m+j;int o=(b*W+m+j)*2;
  p->tz[o][l]=p->z[k];p->tz[o+1][l]=p->zs[k];p->ti[o][l]=p->i[k];p->ti[o+1][l]=p->is[k];}}
IN void tr(V*x){
#pragma GCC unroll 4
 for(int s=1;s<W;s*=2){V lo,hi;
#pragma GCC unroll 16
  for(int l=0;l<W;l++){lo[l]=(l&s)?W+l-s:l;hi[l]=(l&s)?W+l:l+s;}
#pragma GCC unroll 16
  for(int i=0;i<W;i++)if(!(i&s)){V a=x[i],b=x[i+s];x[i]=__builtin_shuffle(a,b,lo);x[i+s]=__builtin_shuffle(a,b,hi);}}}
#define CT(a,b,w,ws) {V u=MIN(a,a-q2),t=shoup(b,w,ws,q);a=u+t;b=u-t+q2;}
#define GS(a,b,w,ws) {V u=a+b,t=a-b+q2;a=MIN(u,u-q2);b=shoup(t,w,ws,q);}
static void ntt(P*p,u32*A){int n=p->n,nv=n/W;V*a=(V*)A;V q=bc(p->q),q2=q+q;int m=1,len=nv/2;
 if(__builtin_ctz(nv)&1){V w=bc(p->z[1]),ws=bc(p->zs[1]);for(int j=0;j<len;j++)CT(a[j],a[j+len],w,ws);m=2;len/=2;}
 for(;len>=2;m*=4,len/=4){int h=len/2;for(int i=0;i<m;i++){int k=m+i;
  V w=bc(p->z[k]),ws=bc(p->zs[k]),w1=bc(p->z[2*k]),s1=bc(p->zs[2*k]),w2=bc(p->z[2*k+1]),s2=bc(p->zs[2*k+1]);V*b=a+2*i*len;
  for(int j=0;j<h;j++){V x0=b[j],x1=b[j+h],x2=b[j+len],x3=b[j+len+h];
   CT(x0,x2,w,ws);CT(x1,x3,w,ws);CT(x0,x1,w1,s1);CT(x2,x3,w2,s2);b[j]=x0;b[j+h]=x1;b[j+len]=x2;b[j+len+h]=x3;}}}
 for(int b=0;b<nv/W;b++){V x[W];for(int i=0;i<W;i++)x[i]=a[b*W+i];tr(x);V*tw=p->tz+b*W*2;
#pragma GCC unroll 4
  for(int mm=1;mm<W;mm*=2){int l=W/2/mm;
#pragma GCC unroll 16
   for(int i=0;i<W;i++)if(!(i&l)){int j=i/(2*l);CT(x[i],x[i+l],tw[2*(mm+j)],tw[2*(mm+j)+1]);}}
  for(int i=0;i<W;i++){V u=MIN(x[i],x[i]-q2);a[b*W+i]=MIN(u,u-q);}}}
// input <2q, output <q, scaled by c (c includes n^-1)
static void intt(P*p,u32*A,u32 c){int n=p->n,nv=n/W;V*a=(V*)A;V q=bc(p->q),q2=q+q;
 for(int b=0;b<nv/W;b++){V x[W];for(int i=0;i<W;i++)x[i]=a[b*W+i];V*tw=p->ti+b*W*2;
#pragma GCC unroll 4
  for(int mm=W/2;mm>=1;mm/=2){int l=W/2/mm;
#pragma GCC unroll 16
   for(int i=0;i<W;i++)if(!(i&l)){int j=i/(2*l);GS(x[i],x[i+l],tw[2*(mm+j)],tw[2*(mm+j)+1]);}}
  tr(x);for(int i=0;i<W;i++)a[b*W+i]=x[i];}
 int len=2,m=nv/4;
 for(;m>=1;m/=4,len*=4){int h=len/2;for(int i=0;i<m;i++){int k=m+i;
  V w=bc(p->i[k]),ws=bc(p->is[k]),w1=bc(p->i[2*k]),s1=bc(p->is[2*k]),w2=bc(p->i[2*k+1]),s2=bc(p->is[2*k+1]);V*b=a+2*i*len;
  for(int j=0;j<h;j++){V x0=b[j],x1=b[j+h],x2=b[j+len],x3=b[j+len+h];
   GS(x0,x1,w1,s1);GS(x2,x3,w2,s2);GS(x0,x2,w,ws);GS(x1,x3,w,ws);b[j]=x0;b[j+h]=x1;b[j+len]=x2;b[j+len+h]=x3;}}}
 if(__builtin_ctz(nv)&1){V w=bc(p->i[1]),ws=bc(p->is[1]);int l=nv/2;for(int j=0;j<l;j++)GS(a[j],a[j+l],w,ws);}
 V w=bc(c),ws=bc(sh(c,p->q));for(int j=0;j<nv;j++){V u=shoup(a[j],w,ws,q);a[j]=MIN(u,u-q);}}
// Montgomery reduce of 64-bit lazy sums (<2^63.5): returns x*2^-32 mod q in [0,4q) for sums of <=8 products
IN V mred(V64 e,V64 o,V q,V qn){e=(e+MUL(MUL(e,qn),q))>>32;o=o+MUL(MUL(o,qn),q);return BL(e,o);}
static u64 rs=88172645463325252ULL;static u64 rn(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
#define BEST(R,body) ({u64 b_=~0ULL;for(int r_=0;r_<R;r_++){u64 t_=__rdtsc();body;t_=__rdtsc()-t_;if(t_<b_)b_=t_;}b_;})
