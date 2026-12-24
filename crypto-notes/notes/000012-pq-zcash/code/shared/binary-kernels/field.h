// GF(2^128), GF(256), linear maps, Keccak, additive FFT
#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <sys/mman.h>
typedef __m128i F; typedef __m512i V; typedef uint64_t u64; typedef uint8_t u8; typedef unsigned __int128 u128;
#define AI static inline __attribute__((always_inline))
AI F fx(F a,F b){return _mm_xor_si128(a,b);}
AI F fred(F lo,F hi){ const F p=_mm_set_epi64x(0,0x87); F t=_mm_clmulepi64_si128(hi,p,0x01); hi=fx(hi,_mm_srli_si128(t,8)); lo=fx(lo,_mm_slli_si128(t,8)); return fx(lo,_mm_clmulepi64_si128(hi,p,0x00));}
AI F fm(F a,F b){F l=_mm_clmulepi64_si128(a,b,0),h=_mm_clmulepi64_si128(a,b,0x11),m=fx(_mm_clmulepi64_si128(a,b,1),_mm_clmulepi64_si128(a,b,0x10)); return fred(fx(l,_mm_slli_si128(m,8)),fx(h,_mm_srli_si128(m,8)));}
AI F fs(F a){return fred(_mm_clmulepi64_si128(a,a,0),_mm_clmulepi64_si128(a,a,0x11));}
AI int fz(F a){return _mm_testz_si128(a,a);}
AI int fe(F a,F b){return fz(fx(a,b));}
#define F0 _mm_setzero_si128()
#define F1 _mm_set_epi64x(0,1)
AI F fsn(F a,int n){while(n--)a=fs(a);return a;}
static F finv(F a){F x=a; F x2=fm(fs(x),x),x3=fm(fs(x2),x),x6=fm(fsn(x3,3),x3),x12=fm(fsn(x6,6),x6),x24=fm(fsn(x12,12),x12),x48=fm(fsn(x24,24),x24),x96=fm(fsn(x48,48),x48),x120=fm(fsn(x96,24),x24),x126=fm(fsn(x120,6),x6),x127=fm(fs(x126),x); return fs(x127);}
AI u128 fu(F a){u128 r; memcpy(&r,&a,16); return r;} AI F uf(u128 a){F r; memcpy(&r,&a,16); return r;}
static void finvn(F*a,int n){F*p=malloc(16*n); F c=F1; for(int i=0;i<n;i++){p[i]=c;c=fm(c,a[i]);} c=finv(c); for(int i=n-1;i>=0;i--){F t=fm(c,p[i]); c=fm(c,a[i]); a[i]=t;} free(p);}
// 4-wide vector field ops (one element per 128-bit lane)
AI V vx(V a,V b){return _mm512_xor_si512(a,b);} AI V vx3(V a,V b,V c){return _mm512_ternarylogic_epi64(a,b,c,0x96);}
AI V vred(V lo,V hi){const V p=_mm512_set1_epi64(0x87); V t=_mm512_clmulepi64_epi128(hi,p,0x01); hi=vx(hi,_mm512_bsrli_epi128(t,8)); return vx3(lo,_mm512_bslli_epi128(t,8),_mm512_clmulepi64_epi128(hi,p,0));}
AI V vm(V a,V b){V l=_mm512_clmulepi64_epi128(a,b,0),h=_mm512_clmulepi64_epi128(a,b,0x11),m=vx(_mm512_clmulepi64_epi128(a,b,1),_mm512_clmulepi64_epi128(a,b,0x10)); return vred(vx(l,_mm512_bslli_epi128(m,8)),vx(h,_mm512_bsrli_epi128(m,8)));}
AI V vs(V a){return vred(_mm512_clmulepi64_epi128(a,a,0),_mm512_clmulepi64_epi128(a,a,0x11));}
AI F vh(V a){__m256i t=_mm256_xor_si256(_mm512_castsi512_si256(a),_mm512_extracti64x4_epi64(a,1)); return fx(_mm256_castsi256_si128(t),_mm256_extracti128_si256(t,1));}
#define VL(p) _mm512_loadu_si512((const void*)(p))
#define VS(p,v) _mm512_storeu_si512((void*)(p),v)
// unreduced dot product, n multiple of 4
static F fdot(const F*a,const F*b,int n){V l=_mm512_setzero_si512(),h=l,m=l; for(int i=0;i<n;i+=4){V x=VL(a+i),y=VL(b+i); l=vx(l,_mm512_clmulepi64_epi128(x,y,0)); h=vx(h,_mm512_clmulepi64_epi128(x,y,0x11)); m=vx3(m,_mm512_clmulepi64_epi128(x,y,1),_mm512_clmulepi64_epi128(x,y,0x10));} return vh(vred(vx(l,_mm512_bslli_epi128(m,8)),vx(h,_mm512_bsrli_epi128(m,8))));}
// out[j] = sum_u a_u^(2^j) b_u, j<8
static void conj8(const F*a,const F*b,int n,F*out){V l[8],h[8],m[8]; for(int j=0;j<8;j++)l[j]=h[j]=m[j]=_mm512_setzero_si512();
 for(int i=0;i<n;i+=4){V x=VL(a+i),y=VL(b+i);
  _Pragma("GCC unroll 8") for(int j=0;j<8;j++){ l[j]=vx(l[j],_mm512_clmulepi64_epi128(x,y,0)); h[j]=vx(h[j],_mm512_clmulepi64_epi128(x,y,0x11)); m[j]=vx3(m[j],_mm512_clmulepi64_epi128(x,y,1),_mm512_clmulepi64_epi128(x,y,0x10)); if(j<7)x=vs(x);} }
 for(int j=0;j<8;j++)out[j]=vh(vred(vx(l[j],_mm512_bslli_epi128(m[j],8)),vx(h[j],_mm512_bsrli_epi128(m[j],8))));}
// GF(256), AES polynomial
static u8 GM[256][256],GI[256]; static u64 MM[256]; static F IO[256]; // MM: gfni matrix of mult by c; IO: embedding
static u8 gm0(u8 a,u8 b){u8 r=0; while(b){if(b&1)r^=a; a=(a<<1)^((a&0x80)?0x1b:0); b>>=1;} return r;}
static u64 mat_cols(const u8*c){u64 m=0; for(int i=0;i<8;i++){u8 row=0; for(int k=0;k<8;k++)row|=((c[k]>>i)&1)<<k; m|=(u64)row<<(8*(7-i));} return m;} // out = sum in_k c[k]
static int gtr(u8 a){u8 t=a,s=0; for(int i=0;i<8;i++){s^=t;t=GM[t][t];} return s;}
// linear maps on 128-bit vectors by byte tables
typedef struct{F t[16][256];}LM;
static void lm_make(LM*m,const F*col){for(int b=0;b<16;b++){m->t[b][0]=F0; for(int k=0;k<8;k++)for(int i=0;i<(1<<k);i++)m->t[b][(1<<k)+i]=fx(m->t[b][i],col[8*b+k]);}}
AI F lm_ap(const LM*m,F a){u8 x[16]; memcpy(x,&a,16); F r=m->t[0][x[0]],s=m->t[1][x[1]]; _Pragma("GCC unroll 7") for(int b=2;b<16;b+=2){r=fx(r,m->t[b][x[b]]);s=fx(s,m->t[b+1][x[b+1]]);} return fx(r,s);}
// inverse of the map e_k -> col[k]; returns 0 if singular
static int lm_inv(const F*col,F*inv){ __m256i a[128]; for(int k=0;k<128;k++)a[k]=_mm256_set_m128i(uf((u128)1<<k),col[k]);
 for(int b=0;b<128;b++){int w=b>>6; u64 mk=1ULL<<(b&63); int p=b; while(p<128&&!(((u64*)&a[p])[w]&mk))p++; if(p==128)return 0; __m256i t=a[p];a[p]=a[b];a[b]=t;
  for(int k=0;k<128;k++){ u64 s=-(u64)((((u64*)&a[k])[w]&mk)!=0&&k!=b); a[k]=_mm256_ternarylogic_epi64(a[k],t,_mm256_set1_epi64x(s),0x78);} }
 for(int k=0;k<128;k++)inv[k]=_mm256_extracti128_si256(a[k],1); return 1;}
// Keccak scalar
static const u64 RC[24]={0x1ULL,0x8082ULL,0x800000000000808aULL,0x8000000080008000ULL,0x808bULL,0x80000001ULL,0x8000000080008081ULL,0x8000000000008009ULL,0x8aULL,0x88ULL,0x80008009ULL,0x8000000aULL,0x8000808bULL,0x800000000000008bULL,0x8000000000008089ULL,0x8000000000008003ULL,0x8000000000008002ULL,0x8000000000000080ULL,0x800aULL,0x800000008000000aULL,0x8000000080008081ULL,0x8000000000008080ULL,0x80000001ULL,0x8000000080008008ULL};
static const int RHO[25]={0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14};
#define PIx(x,y) ((y)+5*((2*(x)+3*(y))%5))
AI u64 rol(u64 a,int r){return r?(a<<r)|(a>>(64-r)):a;}
static void kp(u64*A,int nr){for(int r=24-nr;r<24;r++){u64 C[5],B[25]; for(int x=0;x<5;x++)C[x]=A[x]^A[x+5]^A[x+10]^A[x+15]^A[x+20];
 _Pragma("GCC unroll 5") for(int x=0;x<5;x++){u64 D=C[(x+4)%5]^rol(C[(x+1)%5],1); _Pragma("GCC unroll 5") for(int y=0;y<5;y++)B[PIx(x,y)]=rol(A[x+5*y]^D,RHO[x+5*y]);}
 _Pragma("GCC unroll 25") for(int i=0;i<25;i++)A[i]=B[i]^(~B[i/5*5+(i+1)%5]&B[i/5*5+(i+2)%5]); A[0]^=RC[r];}}
static void kp8(V*A,int nr){for(int r=24-nr;r<24;r++){V C[5],B[25]; _Pragma("GCC unroll 5") for(int x=0;x<5;x++)C[x]=vx3(vx3(A[x],A[x+5],A[x+10]),A[x+15],A[x+20]);
 _Pragma("GCC unroll 5") for(int x=0;x<5;x++){V D=_mm512_rol_epi64(C[(x+1)%5],1); _Pragma("GCC unroll 5") for(int y=0;y<5;y++)B[PIx(x,y)]=_mm512_rolv_epi64(vx3(A[x+5*y],D,C[(x+4)%5]),_mm512_set1_epi64(RHO[x+5*y]));}
 _Pragma("GCC unroll 25") for(int i=0;i<25;i++)A[i]=_mm512_ternarylogic_epi64(B[i],B[i/5*5+(i+1)%5],B[i/5*5+(i+2)%5],0xd2); A[0]=vx(A[0],_mm512_set1_epi64(RC[r]));}}
static double now(){struct timespec t; clock_gettime(CLOCK_THREAD_CPUTIME_ID,&t); return t.tv_sec*1e3+t.tv_nsec*1e-6;}
static u64 nanos(){struct timespec t; clock_gettime(CLOCK_MONOTONIC,&t); return t.tv_sec*1000000000ull+t.tv_nsec;} // nanoseconds
static void*big(size_t n){n=(n+(2<<20)-1)&~(size_t)((2<<20)-1); u8*p=mmap(0,n+(2<<20),3,MAP_PRIVATE|MAP_ANONYMOUS,-1,0); p=(u8*)(((u64)p+(2<<20)-1)&~(u64)((2<<20)-1)); madvise(p,n,MADV_HUGEPAGE); memset(p,0,n); return p;}
// Cantor basis in F (CB); WF[d], W8[d] = point d
static F CB[32]; static u8 W8[256]; static F WF[65536]; static u8 rv[4],th[4],PHI[16];
static F sk(int k,F x){ while(k--)x=fx(fs(x),x); return x;}
static void fft(F*a,int m,int base){for(int k=m-1;k>=0;k--)for(int s=0;s<(1<<m);s+=2<<k){F t=WF[(base+s)>>k]; for(int i=s;i<s+(1<<k);i++){a[i]=fx(a[i],fm(t,a[i+(1<<k)])); a[i+(1<<k)]=fx(a[i+(1<<k)],a[i]);}}}
static void ifft(F*a,int m,int base){for(int k=0;k<m;k++)for(int s=0;s<(1<<m);s+=2<<k){F t=WF[(base+s)>>k]; for(int i=s;i<s+(1<<k);i++){a[i+(1<<k)]=fx(a[i+(1<<k)],a[i]); a[i]=fx(a[i],fm(t,a[i+(1<<k)]));}}}
// 4 transforms side by side
static void fft4(V*a,int m,int base){for(int k=m-1;k>=0;k--)for(int s=0;s<(1<<m);s+=2<<k){V t=_mm512_broadcast_i32x4(WF[(base+s)>>k]); for(int i=s;i<s+(1<<k);i++){a[i]=vx(a[i],vm(t,a[i+(1<<k)])); a[i+(1<<k)]=vx(a[i+(1<<k)],a[i]);}}}
static void ifft4(V*a,int m,int base){for(int k=0;k<m;k++)for(int s=0;s<(1<<m);s+=2<<k){V t=_mm512_broadcast_i32x4(WF[(base+s)>>k]); for(int i=s;i<s+(1<<k);i++){a[i+(1<<k)]=vx(a[i+(1<<k)],a[i]); a[i]=vx(a[i],vm(t,a[i+(1<<k)]));}}}
static int rank8(u8*v,int n){int r=0; u8 a[16]; memcpy(a,v,n); for(int b=7;b>=0;b--){int p=-1; for(int i=r;i<n;i++)if(a[i]>>b&1){p=i;break;} if(p<0)continue; u8 t=a[p];a[p]=a[r];a[r]=t; for(int i=0;i<n;i++)if(i!=r&&(a[i]>>b&1))a[i]^=t; r++;} return r;}
static void f_init(){ for(int a=0;a<256;a++)for(int b=0;b<256;b++){GM[a][b]=gm0(a,b); if(GM[a][b]==1)GI[a]=b;}
 for(int c=0;c<256;c++){u8 col[8]; for(int k=0;k<8;k++)col[k]=GM[c][1<<k]; MM[c]=mat_cols(col);}
 // Cantor basis in F: solve x^2+x=c on span(e_1..e_127): add a dummy column
 F col[128],inv[128]; for(int k=1;k<128;k++){F e=uf((u128)1<<k); col[k]=fx(fs(e),e);} int ok=0; for(int k=0;k<128&&!ok;k++){col[0]=uf((u128)1<<k); ok=lm_inv(col,inv);} static LM q; lm_make(&q,inv);
 CB[0]=F1; for(int i=1;i<32;i++){CB[i]=lm_ap(&q,CB[i-1]); if(!fe(fx(fs(CB[i]),CB[i]),CB[i-1]))abort();}
 WF[0]=F0; for(int d=1;d<65536;d++)WF[d]=fx(WF[d&(d-1)],CB[__builtin_ctz(d)]);
 F g=F0; for(int d=2;d<256;d++){F x=WF[d],x2=fs(x),x4=fs(x2); if(fz(fx(fx(fx(fs(x4),x4),fx(fm(x2,x),x)),F1))){g=x;break;}} if(fz(g))abort();
 F p=F1; IO[0]=F0; for(int k=0;k<8;k++){for(int i=0;i<(1<<k);i++)IO[(1<<k)+i]=fx(IO[i],p); p=fm(p,g);}
 for(int d=0;d<256;d++)for(int c=0;c<256;c++)if(fe(IO[c],WF[d]))W8[d]=c;
 for(int a=2;a<256;a++)for(int b=a+1;b<256;b++)for(int c=b+1;c<256;c++){u8 v[4]={a,b,c,1^a^b^c},p[10]; int n=0; for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)p[n++]=GM[v[i]][v[j]]; if(rank8(p,6)>4)continue; for(int i=0;i<4;i++)p[n++]=GM[v[i]][v[i]]; if(rank8(p,10)!=rank8(p,6)+4)continue;
  memcpy(rv,v,4); for(int i=0;i<4;i++)for(int t=1;t<256;t++){int o=1; for(int k=0;k<10;k++)o&=gtr(GM[t][p[k]])==(k==6+i); if(o)th[i]=t;} goto done;}
 done: for(int a=0;a<16;a++){u8 s=0; for(int i=0;i<4;i++)if(a>>i&1)s^=rv[i]; PHI[a]=s;}
 for(int a=0;a<16;a++)for(int b=0;b<16;b++)for(int i=0;i<4;i++)if(gtr(GM[th[i]][GM[PHI[a]][PHI[b]]])!=((a&b)>>i&1))abort();
}
