// field.h: tower fields on GF(256), byte-sliced vectors, additive NTT, Keccak-p
#include <immintrin.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <sys/mman.h>
typedef __m128i K; typedef __m512i V; typedef uint64_t u64; typedef uint32_t u32; typedef uint16_t u16; typedef uint8_t u8;
#define AI static inline __attribute__((always_inline))
#define NI static __attribute__((noinline))
#define UN _Pragma("GCC unroll 32")
#define R __restrict
#ifdef _OPENMP
#define TL_ thread_local
#define US_ 8
#define PAR _Pragma("omp parallel for schedule(static)")
#define PAD _Pragma("omp parallel for schedule(dynamic)")
#else
#define TL_
#define US_ 40
#define PAR
#define PAD
#endif
#define VL(p) _mm512_loadu_si512((const void*)(p))
#define VS(p,v) _mm512_storeu_si512((void*)(p),v)
#define ZV _mm512_setzero_si512()
AI V vx(V a,V b){return _mm512_xor_si512(a,b);} AI V vx3(V a,V b,V c){return _mm512_ternarylogic_epi64(a,b,c,0x96);}
AI V gm(V a,V b){return _mm512_gf2p8mul_epi8(a,b);}
AI V af(V a,u64 m){return _mm512_gf2p8affine_epi64_epi8(a,_mm512_set1_epi64(m),0);}
AI K kx(K a,K b){return _mm_xor_si128(a,b);} AI int kz(K a){return _mm_testz_si128(a,a);}
#define K0 _mm_setzero_si128()
#define K1 _mm_set_epi64x(0,1)
static double now(){timespec t;clock_gettime(CLOCK_MONOTONIC,&t);return t.tv_sec*1e3+1e-6*t.tv_nsec;}
static void*big(size_t n){n=(n+(2<<20)-1)&~(size_t)((2<<20)-1); u8*p=(u8*)mmap(0,n+(2<<20),3,MAP_PRIVATE|MAP_ANONYMOUS,-1,0); p=(u8*)(((u64)p+(2<<20)-1)&~(u64)((2<<20)-1)); madvise(p,n,MADV_HUGEPAGE); return p;}
// tower: y1^2=B0 y1+1, y_(n+1)^2=y_n y_(n+1)+1; byte p holds the coefficient of prod y_(i+1)^(bit i of p)
#define B0 0x21
static u8 GM[256][256]; static u64 MM[256]; static u16 WB[65536],CBa[16],LG[65536],EX[131072],DU[16]; static u64 DM[4];
template<int N> AI void mulb(const V*a,V*o){ if constexpr(N==1)o[0]=gm(a[0],_mm512_set1_epi8(B0)); else{constexpr int h=N/2; V t[h],l[h]; mulb<h>(a+h,t);
 UN for(int i=0;i<h;i++)l[i]=a[h+i]; UN for(int i=0;i<h;i++)o[h+i]=vx(a[i],t[i]); UN for(int i=0;i<h;i++)o[i]=l[i];}}
template<int N> AI void mul(const V*a,const V*b,V*o){ if constexpr(N==1)o[0]=gm(a[0],b[0]); else{constexpr int h=N/2; V z0[h],z2[h],z1[h],s[h],t[h],w[h];
 mul<h>(a+h,b+h,z2); mul<h>(a,b,z0); UN for(int i=0;i<h;i++)z0[i]=vx(z0[i],z2[i]); mulb<h>(z2,w);
 UN for(int i=0;i<h;i++){o[i]=z0[i]; w[i]=vx(w[i],z0[i]);}
 UN for(int i=0;i<h;i++)s[i]=vx(a[i],a[h+i]),t[i]=vx(b[i],b[h+i]); mul<h>(s,t,z1);
 UN for(int i=0;i<h;i++)o[h+i]=vx(z1[i],w[i]);}}
struct alignas(64) KV{V p[16];};
#include "products.h"
AI void ka(KV*o,const KV*a){UN for(int i=0;i<16;i++)o->p[i]=vx(o->p[i],a->p[i]);}
AI void kma(const KV*a,const KV*b,KV*o){KV t; km(a,b,&t); ka(o,&t);}
AI void kb(K s,KV*o){alignas(16) u8 x[16]; _mm_store_si128((K*)x,s); UN for(int i=0;i<16;i++)o->p[i]=_mm512_set1_epi8(x[i]);}
AI void kms(const KV*a,K s,KV*o){SE t; sex(s,&t); kse(a,&t,o);}
AI void k0(KV*o){UN for(int i=0;i<16;i++)o->p[i]=ZV;}
AI K kget(const KV*a,int i){alignas(16) u8 x[16]; UN for(int p=0;p<16;p++)x[p]=((const u8*)&a->p[p])[i]; return _mm_load_si128((K*)x);}
AI void kset(KV*a,int i,K s){alignas(16) u8 x[16]; _mm_store_si128((K*)x,s); UN for(int p=0;p<16;p++)((u8*)&a->p[p])[i]=x[p];}
static V SI[3][5],SC_[3][5],SA_[4];
template<int n,int T> AI V sl_(V x){V r=gm(_mm512_shuffle_epi8(x,SI[n][0]),SC_[n][0]); UN for(int i=1;i<T;i+=2)r=vx3(r,gm(_mm512_shuffle_epi8(x,SI[n][i]),SC_[n][i]),i+1<T?gm(_mm512_shuffle_epi8(x,SI[n][i+1]),SC_[n][i+1]):ZV); return r;}
static inline K sm(K a,K b){V x=sl_<0,4>(_mm512_broadcast_i32x4(b)),A=_mm512_broadcast_i32x4(a),y[4]; UN for(int j=0;j<4;j++)y[j]=gm(x,_mm512_shuffle_epi8(A,SA_[j]));
 V p=vx(_mm512_shuffle_i64x2(y[0],y[1],0x44),_mm512_shuffle_i64x2(y[0],y[1],0xee)),q=vx(_mm512_shuffle_i64x2(y[2],y[3],0x44),_mm512_shuffle_i64x2(y[2],y[3],0xee)); x=sl_<1,4>(vx(_mm512_shuffle_i64x2(p,q,0x88),_mm512_shuffle_i64x2(p,q,0xdd)));
 x=sl_<2,5>(vx(x,_mm512_shuffle_i64x2(x,x,0xb1))); return kx(_mm512_castsi512_si128(x),_mm512_extracti64x2_epi64(x,2));}
static K smo(K a,K b){KV x,y,z; kb(a,&x);kb(b,&y);km(&x,&y,&z); return kget(&z,0);}   // scalar product (rare)
template<int N> AI void muly(const KV*a,KV*o){UN for(int c=0;c<16;c+=N)mulb<N>(a->p+c,o->p+c);} // times y_(lg N)
NI void taus(const KV*w,KV*o){o[0]=*w; muly<2>(o,o+1); for(int i=0;i<2;i++)muly<4>(o+i,o+2+i); for(int i=0;i<4;i++)muly<8>(o+i,o+4+i); for(int i=0;i<8;i++)muly<16>(o+i,o+8+i);} // o[p]=w tau_p
AI void kc8(const KV*a,u8 c,KV*o){u64 m=MM[c]; UN for(int i=0;i<16;i++)o->p[i]=af(a->p[i],m);}
AI void kv8(const KV*a,V c,KV*o){UN for(int i=0;i<16;i++)o->p[i]=vx(o->p[i],gm(a->p[i],c));}       // o += a*c, c bytes
struct BM{u64 a,b,c;}; AI BM bm(u16 t){return {MM[t&255],MM[t>>8],MM[(t&255)^GM[B0][t>>8]]};}
AI void bma(V xl,V xh,const BM&m,V&l,V&h){l=vx3(l,af(xl,m.a),af(xh,m.b)); h=vx3(h,af(xl,m.b),af(xh,m.c));}  // (l,h)+=t*(xl,xh)
AI void kc16(const KV*a,u16 c,KV*o){BM m=bm(c); UN for(int i=0;i<16;i+=2)bma(a->p[i],a->p[i+1],m,o->p[i],o->p[i+1]);} // o += a*c
AI u16 b16(u16 a,u16 b){return a&&b?EX[LG[a]+LG[b]]:0;}
AI K kfromb(u16 a){return _mm_cvtsi32_si128(a);}
// horizontal sums: 16 vectors -> one K (byte p = xor of the 64 bytes of v[p])
AI V h2(V a,V b){return vx(_mm512_unpacklo_epi8(a,b),_mm512_unpackhi_epi8(a,b));}
AI V h16(const V*v){V a[8],b[4]; UN for(int i=0;i<8;i++)a[i]=h2(v[i],v[i+8]); UN for(int i=0;i<4;i++)b[i]=h2(a[i],a[i+4]); return h2(h2(b[0],b[2]),h2(b[1],b[3]));} // per 128-bit lane
AI K l4(V a){__m256i t=_mm256_xor_si256(_mm512_castsi512_si256(a),_mm512_extracti64x4_epi64(a,1)); return kx(_mm256_castsi256_si128(t),_mm256_extracti128_si256(t,1));}
AI K hs(const KV*a){return l4(h16(a->p));}
static V PA,PB;
AI void tb16(V*a){UN for(int s=0;s<4;s++){V b[16]; UN for(int i=0;i<8;i++)b[2*i]=_mm512_unpacklo_epi8(a[i],a[i+8]),b[2*i+1]=_mm512_unpackhi_epi8(a[i],a[i+8]); UN for(int i=0;i<16;i++)a[i]=b[i];}}
NI void aos2kv(const K*s,KV*o){V a[16]; UN for(int i=0;i<16;i++)a[i]=VL(s+4*i); tb16(a); UN for(int i=0;i<16;i++)o->p[i]=_mm512_permutexvar_epi8(PA,a[i]);}
NI void kv2aos(const KV*v,K*o){V a[16]; UN for(int i=0;i<16;i++)a[i]=_mm512_permutexvar_epi8(PB,v->p[i]); tb16(a); UN for(int i=0;i<16;i++)VS(o+4*i,a[i]);}
// bit transposes: plane (byte z, bit u) <-> 8 lanes (qword u, bit z)
static V PT; AI V t8(V a){return _mm512_gf2p8affine_epi64_epi8(_mm512_set1_epi64(0x8040201008040201ULL),_mm512_shuffle_epi8(a,_mm512_set4_epi32(0x08090a0b,0x0c0d0e0f,0x00010203,0x04050607)),0);}
static V PR; // PT then byte reversal in one permute
AI V l2p(V a){return _mm512_gf2p8affine_epi64_epi8(_mm512_set1_epi64(0x8040201008040201ULL),_mm512_permutexvar_epi8(PR,a),0);}
AI V p2l(V a){return _mm512_permutexvar_epi8(PT,t8(a));}
AI void tq8(const V*a,V*o){V b[8],c[8]; UN for(int i=0;i<4;i++)b[2*i]=_mm512_unpacklo_epi64(a[2*i],a[2*i+1]),b[2*i+1]=_mm512_unpackhi_epi64(a[2*i],a[2*i+1]);
 UN for(int i=0;i<2;i++)UN for(int j=0;j<2;j++)c[4*i+j]=_mm512_shuffle_i64x2(b[4*i+j],b[4*i+2+j],0x88),c[4*i+2+j]=_mm512_shuffle_i64x2(b[4*i+j],b[4*i+2+j],0xdd);
 UN for(int j=0;j<4;j++)o[j]=_mm512_shuffle_i64x2(c[j],c[4+j],0x88),o[4+j]=_mm512_shuffle_i64x2(c[j],c[4+j],0xdd);}
// 64x64 byte transpose: in[m*si], out[z*so]
NI void t64(const V*in,long si,V*out,long so){V T[64]; for(int g=0;g<8;g++){V a[8]; UN for(int i=0;i<8;i++)a[i]=in[(8*g+i)*si]; V o[8]; tq8(a,o); UN for(int j=0;j<8;j++)T[8*j+g]=_mm512_permutexvar_epi8(PT,o[j]);}
 for(int j=0;j<8;j++){V o[8]; tq8(T+8*j,o); UN for(int i=0;i<8;i++)out[(8*j+i)*so]=o[i];}}
// additive NTT on arrays of vectors, twiddles in GF(256): radix-8 pass on layers k+2,k+1,k
#define BF(x,y,m) {x=vx(x,af(y,m)); y=vx(y,x);}
#define IB(x,y,m) {y=vx(y,x); x=vx(x,af(y,m));}
AI void f8(V*r,int q){u64 m=MM[WB[q>>2]]; UN for(int i=0;i<4;i++)BF(r[i],r[i+4],m) UN for(int h=0;h<2;h++){m=MM[WB[(q>>1)+2*h]]; UN for(int i=0;i<2;i++)BF(r[4*h+i],r[4*h+i+2],m)} UN for(int h=0;h<4;h++){m=MM[WB[q+2*h]]; BF(r[2*h],r[2*h+1],m)}}
AI void i8(V*r,int q){u64 m; UN for(int h=0;h<4;h++){m=MM[WB[q+2*h]]; IB(r[2*h],r[2*h+1],m)} UN for(int h=0;h<2;h++){m=MM[WB[(q>>1)+2*h]]; UN for(int i=0;i<2;i++)IB(r[4*h+i],r[4*h+i+2],m)} m=MM[WB[q>>2]]; UN for(int i=0;i<4;i++)IB(r[i],r[i+4],m)}
NI void ntt64(const V*R c,V*R o,long so,int base){V t[64]; for(int i=0;i<8;i++){V r[8]; UN for(int j=0;j<8;j++)r[j]=c[i+8*j]; f8(r,base>>3); UN for(int j=0;j<8;j++)t[i+8*j]=r[j];}
 for(int i=0;i<8;i++){V r[8]; UN for(int j=0;j<8;j++)r[j]=t[8*i+j]; f8(r,base+8*i); UN for(int j=0;j<8;j++)o[(8*i+j)*so]=r[j];}}
NI void intt64(const V*R v,long si,V*R c,int base){for(int i=0;i<8;i++){V r[8]; UN for(int j=0;j<8;j++)r[j]=v[(8*i+j)*si]; i8(r,base+8*i); UN for(int j=0;j<8;j++)c[8*i+j]=r[j];}
 for(int i=0;i<8;i++){V r[8]; UN for(int j=0;j<8;j++)r[j]=c[i+8*j]; i8(r,base>>3); UN for(int j=0;j<8;j++)c[i+8*j]=r[j];}}
#include "transforms.h"
// small transforms on K elements (GF(256) twiddles) and on B elements
static void kn(K*a,int m,int base,int inv){for(int j=0;j<m;j++){int k=inv?j:m-1-j; for(int s=0;s<(1<<m);s+=2<<k){K t=_mm_set1_epi8(WB[(base+s)>>k]); for(int i=s;i<s+(1<<k);i++){K&x=a[i],&y=a[i+(1<<k)]; if(inv)y=kx(y,x); x=kx(x,_mm_gf2p8mul_epi8(t,y)); if(!inv)y=kx(y,x);}}}}
static void bi(u16*a,int m){for(int k=0;k<m;k++)for(int s=0;s<(1<<m);s+=2<<k){u16 t=WB[s>>k]; int lt=LG[t]; for(int i=s;i<s+(1<<k);i++){u16 y=a[i+(1<<k)]^=a[i]; if(t&&y)a[i]^=EX[lt+LG[y]];}}}
// Keccak-p[1600] with HR rounds; 12 gives the permutation of TurboSHAKE (ePrint 2023/342)
#ifndef HR
#define HR 12
#endif
static const u64 RC[24]={0x1ULL,0x8082ULL,0x800000000000808aULL,0x8000000080008000ULL,0x808bULL,0x80000001ULL,0x8000000080008081ULL,0x8000000000008009ULL,0x8aULL,0x88ULL,0x80008009ULL,0x8000000aULL,0x8000808bULL,0x800000000000008bULL,0x8000000000008089ULL,0x8000000000008003ULL,0x8000000000008002ULL,0x8000000000000080ULL,0x800aULL,0x800000008000000aULL,0x8000000080008081ULL,0x8000000000008080ULL,0x80000001ULL,0x8000000080008008ULL};
#define RCi(i) RC[24-HR+(i)]
static constexpr int RHO[25]={0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14};
#define PIx(x,y) ((y)+5*((2*(x)+3*(y))%5))
AI void rd8(V*A){V C[5],B[25]; UN for(int x=0;x<5;x++)C[x]=vx3(vx3(A[x],A[x+5],A[x+10]),A[x+15],A[x+20]);
 UN for(int x=0;x<5;x++){V D=_mm512_rol_epi64(C[(x+1)%5],1); UN for(int y=0;y<5;y++)B[PIx(x,y)]=_mm512_rol_epi64(vx3(A[x+5*y],D,C[(x+4)%5]),RHO[x+5*y]);}
 UN for(int i=0;i<25;i++)A[i]=_mm512_ternarylogic_epi64(B[i],B[i/5*5+(i+1)%5],B[i/5*5+(i+2)%5],0xd2);}
AI void kp8(V*A){for(int r=0;r<HR;r++){rd8(A); A[0]=vx(A[0],_mm512_set1_epi64(RCi(r)));}}
AI u64 rol(u64 a,int r){return r?(a<<r)|(a>>(64-r)):a;}
NI void kp(u64*S){K A[25]; UN for(int i=0;i<25;i++)A[i]=_mm_loadl_epi64((K*)(S+i)); for(int r=0;r<HR;r++){K C[5],B[25]; UN for(int x=0;x<5;x++)C[x]=_mm_ternarylogic_epi64(_mm_ternarylogic_epi64(A[x],A[x+5],A[x+10],0x96),A[x+15],A[x+20],0x96);
 UN for(int x=0;x<5;x++){K D=_mm_rol_epi64(C[(x+1)%5],1); UN for(int y=0;y<5;y++)B[PIx(x,y)]=_mm_rol_epi64(_mm_ternarylogic_epi64(A[x+5*y],D,C[(x+4)%5],0x96),RHO[x+5*y]);}
 UN for(int i=0;i<25;i++)A[i]=_mm_ternarylogic_epi64(B[i],B[i/5*5+(i+1)%5],B[i/5*5+(i+2)%5],0xd2); A[0]=kx(A[0],_mm_loadl_epi64((K*)&RCi(r)));} UN for(int i=0;i<25;i++)_mm_storel_epi64((K*)(S+i),A[i]);}
static V ROT[64]; // byte rotation: out[z]=in[z-r]
static u64 mcols(const u8*c){u64 m=0; for(int i=0;i<8;i++){u8 row=0; for(int k=0;k<8;k++)row|=((c[k]>>i)&1)<<k; m|=(u64)row<<(8*(7-i));} return m;}
static u16 b16s(u16 a,u16 b){u8 a0=a,a1=a>>8,b0=b,b1=b>>8,z2=GM[a1][b1]; return (GM[a0][b0]^z2)|(u16)(GM[a0][b1]^GM[a1][b0]^GM[B0][z2])<<8;}
static void f_init(){for(int a=0;a<256;a++)for(int b=0;b<256;b++){u8 r=0,x=a,y=b; while(y){if(y&1)r^=x; x=(x<<1)^((x&0x80)?0x1b:0); y>>=1;} GM[a][b]=r;}
 for(int a=0;a<256;a++){u8 c[8]; for(int k=0;k<8;k++)c[k]=GM[a][1<<k]; MM[a]=mcols(c);}
 for(int w=0;w<2;w++){u8 t=B0,s=0; if(w)for(int b=1;b<256;b++)if(GM[B0][b]==1)t=b; for(int i=0;i<8;i++){s^=t;t=GM[t][t];} if(s!=1){puts("tower constant");exit(1);}}
 for(int g=256;;g++){u16 x=1;int o=0; do{EX[o]=x;LG[x]=o;x=b16s(x,g);o++;}while(x!=1&&o<65535); if(o==65535&&x==1)break;} for(int i=0;i<65535;i++)EX[65535+i]=EX[i];
 CBa[0]=1; for(int i=1;i<16;i++){int x=2; while((b16(x,x)^x)!=CBa[i-1])x++; CBa[i]=x; if((i<8)!=(x<256)){puts("cantor");exit(1);}}
 WB[0]=0; for(int i=0;i<16;i++)for(int j=0;j<(1<<i);j++)WB[(1<<i)+j]=WB[j]^CBa[i];
 for(int i=0;i<32768;i++)TW[i]=bm(WB[2*i]);
 for(int x=1;x<65536;x++){int m=0; for(int u=0;u<16;u++)m|=(b16(x,1<<u)&1)<<u; if(!(m&(m-1)))DU[__builtin_ctz(m)]=x;}   // bit0(DU[u] e_u')=[u=u']
 for(int k=0;k<4;k++){u8 c[8]; for(int u=0;u<8;u++)c[u]=DU[8*(k&1)+u]>>(8*(k>>1)); DM[k]=mcols(c);}
 u8 t[64]; for(int i=0;i<64;i++)t[i]=8*(i&7)+(i>>3); PT=VL(t); for(int i=0;i<64;i++)t[i]=8*(7-(i&7))+(i>>3); PR=VL(t); for(int i=0;i<64;i++)t[i]=16*(i&3)+(i>>2); PA=VL(t); for(int i=0;i<64;i++)t[i]=4*(i&15)+(i>>4); PB=VL(t);
 for(int n=0;n<3;n++){u8 I[5][64]={},C[5][64]={}; for(int l=0;l<4;l++){int e=n==0?l:n==1?4*(l&1):4*(l&2),c[16]={}; alignas(16) u8 a[16]={},b[16],o[16]; a[e]=1; for(int i=0;i<16;i++){memset(b,0,16); b[i]=1; *(K*)o=smo(*(K*)a,*(K*)b); for(int p=0;p<16;p++)if(o[p]){if(c[p]==4+n/2){puts("sm");exit(1);} I[c[p]][16*l+p]=i; C[c[p]++][16*l+p]=o[p];}}} for(int i=0;i<5;i++)SI[n][i]=VL(I[i]),SC_[n][i]=VL(C[i]);}
 for(int j=0;j<8;j++){for(int i=0;i<64;i++)t[i]=4*j+(i>>4); if(j<4)SA_[j]=VL(t); for(int i=0;i<64;i++)t[i]=8*j+(i>>3); SB_[j]=VL(t);}
 for(int s=0,w=1;s<3;s++,w*=3){u8 u[64]={}; memset(t,0,64); for(int h=0;h<2;h++)for(int i=0;i<(4>>s)*3*w;i++){int lo=i%w,d=i/w%3,hi=i/w/3,a=(2*hi+(d==1))*w+lo,b=a+w; t[32*h+i]=s?32*h+a:2*a+h; u[32*h+i]=s?32*h+b:2*b+h; if(d==2)SM_[s]|=1ULL<<(32*h+i);} SX[s][0]=VL(t);SX[s][1]=VL(u);}
 for(int r=0;r<64;r++){for(int z=0;z<64;z++)t[z]=(z-r)&63; ROT[r]=VL(t);}}
