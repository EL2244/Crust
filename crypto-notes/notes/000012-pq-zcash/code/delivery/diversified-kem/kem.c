// The diversified KEM of scheme.txt. Products by number-theoretic transforms on integers, samplers by register tables or full scans.
// Build switches: PLAIN scans whole tables; LN is the number of 64-bit words in a vector (1 gives scalar code).
// Test switches: HOOK records inner values; NOZERO keeps the outputs of a rejected trial.
// MUT=0 is the scheme. MUT=1 to 11 each plant one fault, which test.c must catch:
//  1, 2, 9: skip the comparison of u, of v, of both; 3: drop the label from the randomness and the mask;
//  4, 7: drop the name, or the hash of b, from the randomness; 5: drop the key from the address word;
//  6: give every address the same matrix; 8: allow seeds of more than 247 bits; 10: leave the stack unwiped;
//  11: drop the multiple of P when the residues are joined.
#include <stdint.h>
#include <string.h>
#ifdef __SSE2__
#include <immintrin.h>
#endif
#define AL __attribute__((aligned(64)))
#define INL static inline __attribute__((always_inline))
#define NI static __attribute__((noinline))
#ifndef MUT
#define MUT 0
#endif
#include "tables.h"
#include "id.h"
typedef uint8_t u8;typedef int16_t i16;typedef uint32_t u32;typedef uint64_t u64;typedef int32_t i32;typedef int64_t i64;
#ifndef LN
#if defined(__AVX512F__)
#define LN 8
#elif defined(__AVX2__)
#define LN 4
#else
#define LN 2
#endif
#endif
#if defined(__AVX512F__)&&!defined(PLAIN)
#define Z512
#elif defined(__AVX2__)&&!defined(PLAIN)
#define Z256
#elif defined(__SSE4_1__)&&!defined(PLAIN)&&LN>1
#define Z128
#endif
enum{N=256,M=1024,LB=1536,LU=1408,LV=160,LC=1584};
static const u64 RCK[24]={1,0x8082,0x800000000000808aULL,0x8000000080008000ULL,0x808b,0x80000001,0x8000000080008081ULL,0x8000000000008009ULL,0x8a,0x88,0x80008009,0x8000000a,0x8000808b,0x800000000000008bULL,0x8000000000008089ULL,0x8000000000008003ULL,0x8000000000008002ULL,0x8000000000000080ULL,0x800a,0x800000008000000aULL,0x8000000080008081ULL,0x8000000000008080ULL,0x80000001,0x8000000080008008ULL};
static const int RO[25]={0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14};
#define ROL(x,n) ((n)?((x)<<(n))|((x)>>(64-(n))):(x))
#define U5 _Pragma("GCC unroll 5")
#define RND(T,X3,CH,a,e,r) {T c[5],d[5],b[5];U5 for(int x=0;x<5;x++)c[x]=X3(X3(a[x],a[x+5],a[x+10]),a[x+15],a[x+20]);U5 for(int x=0;x<5;x++)d[x]=ROL(c[(x+1)%5],1);\
 U5 for(int y=0;y<5;y++){U5 for(int x=0;x<5;x++){int s=(x+3*y)%5,i=s+5*x;T t=X3(a[i],c[(s+4)%5],d[s]);b[x]=ROL(t,RO[i]);}U5 for(int x=0;x<5;x++)e[5*y+x]=CH(b[x],b[(x+1)%5],b[(x+2)%5]);}e[0]^=RCK[r];}
#define X3P(a,b,c) ((a)^((b)^(c)))
#define CHP(a,b,c) ((a)^(~(b)&(c)))
static long NK; // call counter for timing.c
static void kec1(u64*s){u64 a[25],e[25];NK++;memcpy(a,s,200);for(int r=0;r<24;r+=2){RND(u64,X3P,CHP,a,e,r)RND(u64,X3P,CHP,e,a,r+1)}memcpy(s,a,200);}
#if LN==1
typedef u64 vq;
#define kec kec1
#else
typedef u64 vq __attribute__((vector_size(8*LN)));
#ifdef Z512
#define X3V(a,b,c) (vq)_mm512_ternarylogic_epi64((__m512i)(a),(__m512i)(b),(__m512i)(c),0x96)
#define CHV(a,b,c) (vq)_mm512_ternarylogic_epi64((__m512i)(a),(__m512i)(b),(__m512i)(c),0xd2)
#else
#define X3V X3P
#define CHV CHP
#endif
static void kec(vq*s){vq a[25],e[25];NK+=LN;_Pragma("GCC unroll 25")for(int i=0;i<25;i++)a[i]=s[i];for(int r=0;r<24;r+=2){RND(vq,X3V,CHV,a,e,r)RND(vq,X3V,CHV,e,a,r+1)}_Pragma("GCC unroll 25")for(int i=0;i<25;i++)s[i]=a[i];}
#endif
enum{tT,tS,tG,tX,tE,tH,tC,tM,tK,NTAG};static const char*TAG[NTAG]={"T","S","sg","X","E","Hb","Gc","M","K"};static u64 PRE[NTAG][25];
static int absorb(u64*a,u64*w,int tag,const u8*in,int l){memcpy(a,PRE[tag],200);for(;l>=136;l-=136,in+=136){memcpy(w,in,136);for(int i=0;i<17;i++)a[i]^=w[i];kec1(a);}memset(w,0,136);memcpy(w,in,l);return l;}
static void O(int tag,void*o,int n,const void*in,int l){u64 a[25],w[17];l=absorb(a,w,tag,in,l);((u8*)w)[l]^=4;w[16]^=1ULL<<63;for(int i=0;i<17;i++)a[i]^=w[i];for(u8*p=o;n>0;p+=136,n-=136){kec1(a);memcpy(p,a,n<136?n:136);}}
static void O8(int tag,void*o,int n,const void*in,int l){u64 a[25],w[17];l=absorb(a,w,tag,in,l);((u8*)w)[l+1]^=4;w[16]^=1ULL<<63;for(int i=0;i<17;i++)a[i]^=w[i]; // l < 135 at every call
 for(int g=0;g<8;g+=LN){vq s[25];u64 x[LN];for(int i=0;i<25;i++)s[i]=a[i]-(vq){0};for(int j=0;j<LN;j++)x[j]=a[l/8]^(u64)(g+j)<<8*(l%8);memcpy(s+l/8,x,8*LN);
  u64*p=(u64*)o+g;for(int r=n/64;r>0;r-=17){kec(s);for(int i=0;i<17&&i<r;i++,p+=8)memcpy(p,s+i,8*LN);}}}
// ---- samplers
static i32 HN[32] AL,HW[256] AL; // heap order, thresholds less 1; entry 0 = the escape threshold less 1
static u8 BW[4][256] AL; // HW by byte planes, xor 128
INL void resid(i32*f,const u64*y,const i64(*C)[3],int n2){u64 y0[16] AL,y1[16] AL,y2[16] AL,c[16] AL;for(int i=0;i<16;i++)y0[i]=y[i]>>1,y1[i]=y[16+i]>>1,y2[i]=y[32+i]>>1,c[i]=0;
 for(int g=0;g<16;g+=2*LN){vq a0,a1,a2,b0,b1,b2,s={0},t={0};memcpy(&a0,y0+g,8*LN);memcpy(&a1,y1+g,8*LN);memcpy(&a2,y2+g,8*LN);memcpy(&b0,y0+g+LN,8*LN);memcpy(&b1,y1+g+LN,8*LN);memcpy(&b2,y2+g+LN,8*LN);
  for(int j=0;j<n2;j++){u64 p=C[j][0],q=C[j][1],r=C[j][2];s+=(p-a0-((q-a1-((r-a2)>>63))>>63))>>63;t+=(p-b0-((q-b1-((r-b2)>>63))>>63))>>63;}memcpy(c+g,&s,8*LN);memcpy(c+g+LN,&t,8*LN);}
 for(int i=0;i<16;i++)f[i]=c[i];}
INL void chi(i32*restrict o,const u32*restrict x,int l,int wide){i32 f[16] AL,cn[16] AL,n1=wide?256:32;if(wide)resid(f,(u64*)(x+l),W2,769);else resid(f,(u64*)(x+l),N2,68);
#ifdef Z512
 typedef __m512i Z;const i32*H=wide?HW:HN;Z T[16],m1=_mm512_set1_epi32(-1),cv=_mm512_setzero_si512(),te=_mm512_set1_epi32(H[0]),t0=_mm512_set1_epi32(H[1]),two=_mm512_set1_epi32(2),nn=_mm512_set1_epi32(n1);for(int i=0;i<n1/16;i++)T[i]=_mm512_load_si512(H+16*i);
#define STEP(t) {__mmask16 k=_mm512_cmpgt_epi32_mask(z,t);d=_mm512_add_epi32(d,d);d=_mm512_mask_sub_epi32(d,k,d,m1);kk=k;}
#define P2(i) _mm512_permutex2var_epi32(T[i],d,T[i+1])
#define BL _mm512_mask_blend_epi32
 for(int i=0;i<l;i+=16){Z z=_mm512_srli_epi32(_mm512_loadu_si512(x+i),1);__mmask16 ke=_mm512_cmpgt_epi32_mask(z,te),k0=_mm512_cmpgt_epi32_mask(z,t0),kk,k1;Z d=_mm512_mask_sub_epi32(two,k0,two,m1);
  STEP(_mm512_permutexvar_epi32(d,T[0]))k1=kk;STEP(_mm512_permutexvar_epi32(d,T[0]))STEP(_mm512_permutexvar_epi32(d,T[0]))STEP(_mm512_permutexvar_epi32(d,T[1]))
  if(wide){STEP(P2(2))STEP(BL(k0,P2(4),P2(6)))STEP(BL(k0,BL(k1,P2(8),P2(10)),BL(k1,P2(12),P2(14))))}
  _mm512_storeu_si512(o+i,_mm512_sub_epi32(d,nn));cv=_mm512_mask_sub_epi32(cv,ke,cv,m1);}
 _mm512_store_si512(cn,cv);{i32 s=0;for(int i=0;i<16;i++){i32 t=cn[i];cn[i]=s;s+=t;}}cv=_mm512_load_si512(cn);Z fv=_mm512_load_si512(f),one=_mm512_set1_epi32(1),st=_mm512_set1_epi32(16);
 for(int i=0;i<l;i+=16){Z w=_mm512_loadu_si512(x+i);__mmask16 ke=_mm512_cmpgt_epi32_mask(_mm512_srli_epi32(w,1),te);Z m=BL(ke,_mm512_loadu_si512(o+i),_mm512_maskz_permutexvar_epi32(_mm512_cmplt_epi32_mask(cv,st),cv,fv));
  cv=_mm512_mask_sub_epi32(cv,ke,cv,m1);_mm512_storeu_si512(o+i,_mm512_mask_sub_epi32(m,_mm512_test_epi32_mask(w,one),_mm512_setzero_si512(),m));}
#elif defined(Z256)
 typedef __m256i Y;const i32*H=wide?HW:HN;const Y*T=(const Y*)H;Y te=_mm256_set1_epi32(H[0]),t0=_mm256_set1_epi32(H[1]),two=_mm256_set1_epi32(2),nn=_mm256_set1_epi32(n1),cv[2]={0};
#define STEP(k,t) Y k=_mm256_cmpgt_epi32(z,t);d=_mm256_sub_epi32(_mm256_add_epi32(d,d),k);
#define P1(i) _mm256_permutevar8x32_epi32(T[i],d)
#define BL(k,a,b) (Y)_mm256_blendv_ps((__m256)(a),(__m256)(b),(__m256)(k))
#define B2(k,i) BL(k,P1(i),P1(i+1))
#define B4(k,j,i) BL(k,B2(j,i),B2(j,i+2))
#define B8(k,j,h,i) BL(k,B4(j,h,i),B4(j,h,i+4))
 for(int i=0;i<l;i+=16)_Pragma("GCC unroll 2")for(int h=0;h<2;h++){Y z=_mm256_srli_epi32(_mm256_loadu_si256((Y*)(x+i+8*h)),1),k0=_mm256_cmpgt_epi32(z,t0),d=_mm256_sub_epi32(two,k0);cv[h]=_mm256_sub_epi32(cv[h],_mm256_cmpgt_epi32(z,te));
  STEP(k1,P1(0))STEP(k2,P1(0))STEP(k3,P1(1))STEP(k4,B2(k0,2))
  if(wide){STEP(k5,B4(k0,k1,4))STEP(k6,B8(k0,k1,k2,8))STEP(k7,BL(k0,B8(k1,k2,k3,16),B8(k1,k2,k3,24)))}
  _mm256_storeu_si256((Y*)(o+i+8*h),_mm256_sub_epi32(d,nn));}
 memcpy(cn,cv,64);{i32 s=0;for(int i=0;i<16;i++){i32 t=cn[i];cn[i]=s;s+=t;}}memcpy(cv,cn,64);Y f0=*(Y*)f,f1=*(Y*)(f+8),st=_mm256_set1_epi32(16);
 for(int i=0;i<l;i+=16)_Pragma("GCC unroll 2")for(int h=0;h<2;h++){Y w=_mm256_loadu_si256((Y*)(x+i+8*h)),c=cv[h],ke=_mm256_cmpgt_epi32(_mm256_srli_epi32(w,1),te),s=_mm256_srai_epi32(_mm256_slli_epi32(w,31),31),
  v=BL(_mm256_slli_epi32(c,28),_mm256_permutevar8x32_epi32(f0,c),_mm256_permutevar8x32_epi32(f1,c))&_mm256_cmpgt_epi32(st,c),m=BL(ke,_mm256_loadu_si256((Y*)(o+i+8*h)),v);cv[h]=_mm256_sub_epi32(c,ke);_mm256_storeu_si256((Y*)(o+i+8*h),_mm256_sub_epi32(m^s,s));}
#else
 const i32*C=wide?W1:N1;memset(cn,0,64);
#ifdef Z128 // 16 draws at once on byte planes, byte shuffles as tables
 typedef __m128i X;
#define P1(p,i) _mm_shuffle_epi8(((X*)BW[p])[i],d)
#define BL(k,a,b) _mm_blendv_epi8(a,b,k)
#define L0(p) P1(p,0)
#define L4(p) P1(p,1)
#define L5(p) BL(k0,P1(p,2),P1(p,3))
#define L6(p) BL(k0,BL(k1,P1(p,4),P1(p,5)),BL(k1,P1(p,6),P1(p,7)))
#define L7(p) BL(k0,BL(k1,BL(k2,P1(p,8),P1(p,9)),BL(k2,P1(p,10),P1(p,11))),BL(k1,BL(k2,P1(p,12),P1(p,13)),BL(k2,P1(p,14),P1(p,15))))
#define GT _mm_cmpgt_epi8
#define STEP(k,L) X k=GT(z0,L(0));t=L(1);k=GT(z1,t)|(_mm_cmpeq_epi8(z1,t)&k);t=L(2);k=GT(z2,t)|(_mm_cmpeq_epi8(z2,t)&k);t=L(3);k=GT(z3,t)|(_mm_cmpeq_epi8(z3,t)&k);D=_mm_sub_epi8(_mm_add_epi8(D,D),k);d=D&m7;
 if(wide)for(int b=0;b<l;b+=16){X sh=_mm_setr_epi8(0,4,8,12,1,5,9,13,2,6,10,14,3,7,11,15),hi=_mm_set1_epi8(-128),m7=_mm_set1_epi8(15),w[4],e[4],t,D=_mm_set1_epi8(1),d=D,O=_mm_setzero_si128();
  for(int i=0;i<4;i++){w[i]=_mm_srli_epi32(_mm_loadu_si128((X*)(x+b)+i),1);e[i]=_mm_cmpgt_epi32(w[i],_mm_set1_epi32(HW[0]));w[i]=_mm_shuffle_epi8(w[i],sh)^hi;((X*)cn)[i]=_mm_sub_epi32(((X*)cn)[i],e[i]);}
  X p=_mm_unpacklo_epi32(w[0],w[1]),q=_mm_unpackhi_epi32(w[0],w[1]),r=_mm_unpacklo_epi32(w[2],w[3]),s=_mm_unpackhi_epi32(w[2],w[3]),z0=_mm_unpacklo_epi64(p,r),z1=_mm_unpackhi_epi64(p,r),z2=_mm_unpacklo_epi64(q,s),z3=_mm_unpackhi_epi64(q,s);
  STEP(k0,L0)STEP(k1,L0)STEP(k2,L0)STEP(k3,L0)STEP(k4,L4)STEP(k5,L5)STEP(k6,L6)STEP(k7,L7)
  p=_mm_unpacklo_epi8(D,O);q=_mm_unpackhi_epi8(D,O);X*y=(X*)(o+b);y[0]=_mm_sub_epi32(_mm_unpacklo_epi16(p,O),e[0]);y[1]=_mm_sub_epi32(_mm_unpackhi_epi16(p,O),e[1]);y[2]=_mm_sub_epi32(_mm_unpacklo_epi16(q,O),e[2]);y[3]=_mm_sub_epi32(_mm_unpackhi_epi16(q,O),e[3]);}else
#endif
 for(int b=0;b<l;b+=16){i32 c[16]={0},z[16];for(int i=0;i<16;i++)z[i]=x[b+i]>>1;for(int j=0;j<n1;j++)for(int i=0;i<16;i++)c[i]+=(u32)(C[j]-1-z[i])>>31;for(int i=0;i<16;i++)o[b+i]=c[i],cn[i]+=(u32)(n1-1-c[i])>>31;}
 {i32 s=0;for(int i=0;i<16;i++){i32 t=cn[i];cn[i]=s;s+=t;}}
#ifdef Z128
 X*F=(X*)f,fa=_mm_packus_epi32(F[0],F[1]),fb=_mm_packus_epi32(F[2],F[3]),fm=_mm_set1_epi16(255),fl=_mm_packus_epi16(fa&fm,fb&fm),fh=_mm_packus_epi16(_mm_srli_epi16(fa,8),_mm_srli_epi16(fb,8));
#endif
 for(int b=0;b<l;b+=16){i32 v[16] AL={0};
#ifdef Z128
  X*c=(X*)cn,k=_mm_adds_epu8(_mm_packus_epi16(_mm_packus_epi32(c[0],c[1]),_mm_packus_epi32(c[2],c[3])),_mm_set1_epi8(112)),p=_mm_shuffle_epi8(fl,k),q=_mm_shuffle_epi8(fh,k),r=_mm_unpacklo_epi8(p,q),s=_mm_unpackhi_epi8(p,q),O=_mm_setzero_si128(),*V=(X*)v; // rank >= 16 sets bit 7: 0
  V[0]=_mm_unpacklo_epi16(r,O);V[1]=_mm_unpackhi_epi16(r,O);V[2]=_mm_unpacklo_epi16(s,O);V[3]=_mm_unpackhi_epi16(s,O);
#else
  for(int j=0;j<16;j++)for(int i=0;i<16;i++)v[i]|=f[j]&(((cn[i]^j)-1)>>31);
#endif
  for(int i=0;i<16;i++){i32 e=(n1-1-o[b+i])>>31,s=-(x[b+i]&1),m=(o[b+i]&~e)|(v[i]&e);cn[i]-=e;o[b+i]=(m^s)-s;}}
#endif
}
static void nar(i32*o,const u32*x){chi(o,x,M,0);}
static void chiw(i32*o,const u32*x,int l){chi(o,x,l,1);}
INL void wide(u32*restrict e,const u32*x,int l){i32 z[4*1280] AL;chiw(z,x,4*l);for(int i=0;i<l;i++)e[i]=z[i]+16*z[l+i]+256*z[2*l+i]+4096*z[3*l+i];}
// ---- products in Z[X]/(X^256 + 1), modulo four primes and then modulo 2^32. A word holds four 16-bit residues; nl entries are interleaved.
// tables.py makes the constants, and sizes.cc bounds all sums and results below 2^15. VD and VH count the residues in a vector and in a vector of at most four words.
#if LN==1
typedef i16 vd,vh;enum{VD=1,VH=1};
#define ALL(T,w,i) (w)[(i)&3]
#define MH(T,a,b) (i16)((a)*(b)>>16)
#define MR(T,a,b) (i16)(((a)*(b)+16384)>>15)
#else
enum{VD=4*LN,VH=LN>4?16:VD};
typedef uint16_t vd __attribute__((vector_size(2*VD),may_alias)),vh __attribute__((vector_size(2*VH),may_alias));typedef u64 vdq __attribute__((vector_size(2*VD))),vhq __attribute__((vector_size(2*VH)));
INL u64 word(const i16*w){u64 x;memcpy(&x,w,8);return x;}
#define ALL(T,w,i) (T)(word(w)-(T##q){0})
#define MH(T,a,b) T##op(mulhi,a,b)
#define MR(T,a,b) T##op(mulhrs,a,b)
#if LN==8&&defined(__AVX512BW__)
#define vdop(f,a,b) (vd)_mm512_##f##_epi16((__m512i)(a),(__m512i)(b))
#define vhop(f,a,b) (vh)_mm256_##f##_epi16((__m256i)(a),(__m256i)(b))
#elif LN==4&&defined(__AVX2__)
#define vdop(f,a,b) (vd)_mm256_##f##_epi16((__m256i)(a),(__m256i)(b))
#elif LN==2&&defined(__SSSE3__)
#define vdop(f,a,b) (vd)_mm_##f##_epi16((__m128i)(a),(__m128i)(b))
#else
#define WIDE(T) typedef i16 T##s __attribute__((vector_size(sizeof(T))));typedef i32 T##w __attribute__((vector_size(2*sizeof(T))));INL T##w T##mul(T a,T b){return __builtin_convertvector((T##s)a,T##w)*__builtin_convertvector((T##s)b,T##w);}\
 INL T T##mulhi(T a,T b){return __builtin_convertvector(T##mul(a,b)>>16,T);}INL T T##mulhrs(T a,T b){return __builtin_convertvector((T##mul(a,b)+16384)>>15,T);}
WIDE(vd)WIDE(vh)
#define vdop(f,a,b) vd##f(a,b)
#define vhop(f,a,b) vh##f(a,b)
INL vd vdmadd(vd a,vd b){vdw p=vdmul(a,b);typedef u64 q __attribute__((vector_size(4*VD)));typedef u32 d __attribute__((vector_size(2*VD)));return (vd)__builtin_convertvector((q)p+((q)p>>32),d);}
#endif
#ifndef vhop
#define vhop vdop
#endif
#endif
#define MUL(T,a,w,v,i) (T)(MH(T,a,w)-MH(T,(T)((a)*(T)(v)),ALL(T,PR,i)))      // a w / 2^16, given v = w / p mod 2^16
#define RED(T,a,i) (T)((a)-MR(T,a,ALL(T,RV,i))*ALL(T,PR,i))
#define TW(T,a,t,k) MUL(T,a,ALL(T,t##W[k],i),ALL(T,t##V[k],i),i)
#define BF(T,a,b,k) {T p=TW(T,b,F,k);b=a-p;a+=p;}
#define BI(T,a,b,k) {T p=a-b;a+=b;b=TW(T,p,G,k);}
#define PASS(T,L,g,...) for(int h=256*nl/g,k=g,s=0;k<2*g;k++,s+=4*h)for(int i=0;i<h;i+=L){T*r=(T*)(a+s+i);int e=h/L;T r0=r[0],r1=r[e],r2=r[2*e],r3=r[3*e];__VA_ARGS__ r[0]=r0;r[e]=r1;r[2*e]=r2;r[3*e]=r3;}
#define FWD(T,L,g) PASS(T,L,g,if(g>1)r0=RED(T,r0,i),r1=RED(T,r1,i);BF(T,r0,r2,k)BF(T,r1,r3,k)BF(T,r0,r1,2*k)BF(T,r2,r3,2*k+1))
#define INV(T,L,g) PASS(T,L,g,BI(T,r0,r1,2*k)BI(T,r2,r3,2*k+1)r0=RED(T,r0,i);BI(T,r0,r2,k)BI(T,r1,r3,k)if(g==1)r0=TW(T,r0,G,0),r1=TW(T,r1,G,0);else r0=RED(T,r0,i),r1=RED(T,r1,i);)
// the low (o = 0) or high (o = 1) halves of the 32-bit words at x, each four times
#if LN>1
typedef uint16_t vx __attribute__((vector_size(VD)));typedef u32 vy __attribute__((vector_size(VD)));
#define R4(n) n,n,n,n
#if LN==8
#define HALF(x,o) __builtin_shufflevector((vx)x,(vx)x,R4(o),R4(2+o),R4(4+o),R4(6+o),R4(8+o),R4(10+o),R4(12+o),R4(14+o))
#elif LN==4
#define HALF(x,o) __builtin_shufflevector((vx)x,(vx)x,R4(o),R4(2+o),R4(4+o),R4(6+o))
#else
#define HALF(x,o) __builtin_shufflevector((vx)x,(vx)x,R4(o),R4(2+o))
#endif
#endif
INL void fwd(i16*restrict a,const u32*restrict x,const int nl,const int narrow){for(int i=0;i<4*N*nl;i+=VD){
#if LN==1
  vd l=x[i/4],h=(x[i/4]+32768)>>16;
#else
  vy y,z;memcpy(&y,x+i/4,VD);z=y+32768;vd l=HALF(y,0),h=HALF(z,1);
#endif
  if(!narrow)l=TW(vd,h,F,0)+RED(vd,l,i);*(vd*)(a+i)=l;}
 FWD(vd,VD,1)FWD(vd,VD,4)FWD(vd,VD,16)if(nl==4){FWD(vh,VH,64)}else{FWD(vd,VD,64)}}
static void small(i16*a){for(int i=0;i<4*M;i+=VD)*(vd*)(a+i)=RED(vd,*(vd*)(a+i),i);}
static void fwd4(i16*restrict a,const u32*restrict x){fwd(a,x,4,0);}
static void fwd16(i16*restrict a,const u32*restrict x){fwd(a,x,16,0);}
static void fwdn(i16*restrict a,const i32*restrict x){fwd(a,(const u32*)x,4,1);small(a);} // the narrow factor
// x = sum t P/p - k P, where k is the nearest integer to sum t/p
INL void crt(u32*restrict o,const i16*restrict a,int n){
#if LN==1
 for(int i=0;i<n;i++,a+=4){u32 y=0;i32 z=1<<26;for(int j=0;j<4;j++)y+=a[j]*CL[j]+((u32)(a[j]*CH[j])<<16),z+=a[j]*CW[j];o[i]=y-(MUT==11?0:(z>>27)*P32);}
#else
 typedef u32 U __attribute__((vector_size(2*VD)));typedef i32 S __attribute__((vector_size(2*VD)));
 for(int i=0;i<n;i+=LN){vd t=*(vd*)(a+4*i);U y=(U)vdop(madd,t,ALL(vd,CL,0))+((U)vdop(madd,t,ALL(vd,CH,0))<<16),z=(U)vdop(madd,t,ALL(vd,CW,0));y+=(U)((vdq)y>>32);z+=(U)((vdq)z>>32);
  if(MUT!=11)y-=(U)((S)(z+(1<<26))>>27)*P32;vy w=__builtin_convertvector((vdq)y,vy);memcpy(o+i,&w,VD);}
#endif
}
// o gets four words, the sums of the sixteen words of t four by four
INL void fold(i16*restrict o,const vh*t){
#define SH(a,b,...) (vh)__builtin_shufflevector((vhq)(a),(vhq)(b),__VA_ARGS__)
#if LN==1
 for(int i=0;i<16;i++){const vh*u=t+i/4*16+i%4;vh x=u[0]+u[4];x=RED(vh,x,i)+u[8]+u[12];o[i]=RED(vh,x,i);}
#elif LN==2
 for(int j=0;j<2;j++,t+=4){vh x=t[0]+t[1],y=t[2]+t[3],z=SH(x,y,0,2);z=RED(vh,z,0)+SH(x,y,1,3);((vh*)o)[j]=RED(vh,z,0);}
#else
 vh x=SH(t[0],t[1],0,4,2,6)+SH(t[0],t[1],1,5,3,7),y=SH(t[2],t[3],0,4,2,6)+SH(t[2],t[3],1,5,3,7),z=SH(x,y,0,1,6,7);z=RED(vh,z,0)+SH(x,y,2,3,4,5);*(vh*)o=RED(vh,z,0);
#endif
}
#define UN _Pragma("GCC unroll 64")
static void inv4(u32*restrict o,i16*restrict a){const int nl=4;INV(vh,VH,64)INV(vd,VD,16)INV(vd,VD,4)INV(vd,VD,1)crt(o,a,M);}
NI void dot(u32*restrict o,const i16*restrict c,const i16*restrict b){i16 t[4*M] AL,z[4*N] AL,*a=t;for(int i=0;i<4*M;i+=VD){vd y=*(vd*)(b+i);*(vd*)(a+i)=MUL(vd,*(vd*)(c+i),y,y*ALL(vd,PV,i),i);}
 {const int nl=4;INV(vh,VH,64)}for(int i=0;i<4*N;i+=16)fold(z+i,(vh*)(t+4*i));a=z;const int nl=1;INV(vh,VH,16)INV(vd,VD,4)INV(vd,VD,1)crt(o,a,N);}
static void mulAs(i16*restrict o,const i16*A,const i16*s){for(int f=0;f<4*M;f+=16){vh t[64/VH];UN for(int i=0;i<64;i+=VH){vh y=*(vh*)(s+f+i%16);t[i/VH]=MUL(vh,*(vh*)(A+4*f+i),y,y*ALL(vh,PV,i),i);}fold(o+f,t);}}
NI void mulrA(i16*restrict o,const i16*A,const i16*r){i16 v[4*M] AL;for(int i=0;i<4*M;i+=VD)*(vd*)(v+i)=*(vd*)(r+i)*ALL(vd,PV,i);
 for(int f=0;f<4*M;f+=16)UN for(int i=0;i<16;i+=VH){vh t[4];UN for(int j=0;j<4;j++)t[j]=MUL(vh,*(vh*)(A+4*f+16*j+i),ALL(vh,r+f+4*j,i),ALL(vh,v+f+4*j,i),i);vh x=t[0]+t[1];x=RED(vh,x,i)+t[2]+t[3];*(vh*)(o+f+i)=RED(vh,x,i);}}
// ---- packing, code
INL void unp(u32*restrict a,const u8*restrict b,const int B,int n){for(int i=0;i<n;i+=8,b+=B){unsigned __int128 w=0;memcpy(&w,b,B);_Pragma("GCC unroll 8")for(int j=0;j<8;j++)a[i+j]=(u32)(w>>(j*B))&((1u<<B)-1);}}
INL void pk(u8*restrict b,const u32*restrict a,const int B,int n){for(int i=0;i<n;i+=8,b+=B){u64 x=0,y=0;_Pragma("GCC unroll 4")for(int j=0;j<4;j++)x|=(u64)a[i+j]<<(j*B),y|=(u64)a[i+4+j]<<(j*B);unsigned __int128 w=x|(unsigned __int128)y<<(4*B);memcpy(b,&w,B);}}
static void encode(u8*w,const u8*mu){u8 g[N];for(int i=0;i<N;i++)g[i]=mu[i>>3]>>(i&7)&1;int p=1;for(int i=0;i<4;i++)w[i]=g[0];for(int L=4;L<N;p+=L-1,L*=2){u8 par=0;for(int i=0;i<L-1;i++)par^=w[L+i]=g[p+i];w[2*L-1]=par;for(int i=0;i<L;i++)w[i]^=w[L+i];}}
INL i32 mn(i32 a,i32 b){i32 d=a-b;return b+(d&(d>>31));}
INL void up(i32*restrict w,i32*restrict m,const i32*restrict l,const int L){i32 par=0,k[128];
 for(int i=0;i<L;i++){i32 y=l[L+i]+((l[i]^-w[i])+w[i]),s=y>>31;k[i]=(((y^s)-s)<<8)|i;m[i]=-s;par^=s;}
 for(int h=L/2;h;h/=2)for(int i=0;i<h;i++)k[i]=mn(k[i],k[i+h]);
 i32 z=k[0]&255;for(int i=0;i<L;i++){i32 b=m[i]^(par&(u32)((i^z)-1)>>31);m[i]=b;w[L+i]=b;w[i]^=b;}}
static void decode(u8*mu,const i32*lam){i32 l[2*N] AL,m[N+8] AL,w[N] AL;memcpy(l+N,lam,4*N);
 _Pragma("GCC unroll 8")for(int L=N/2;L>=4;L/=2)for(int i=0;i<L;i++){i32 y=l[2*L+i],z=l[3*L+i],sy=y>>31,sz=z>>31,c=mn((y^sy)-sy,(z^sz)-sz),s=sy^sz;l[L+i]=(c^s)-s;}
 w[0]=w[1]=w[2]=w[3]=m[0]=-((l[4]+l[5]+l[6]+l[7])>>31);up(w,m+1,l+8,4);up(w,m+4,l+16,8);up(w,m+11,l+32,16);up(w,m+26,l+64,32);up(w,m+57,l+128,64);up(w,m+120,l+256,128);m[247]=0;
 for(int i=0;i<31;i++){u8 t=0;for(int j=0;j<8;j++)t|=m[8*i+j]<<j;mu[i]=t;}mu[31]=0;}
// ---- the scheme
typedef struct{i16 s[4*M] AL;u8 dk[32];}Key;typedef struct{i16 A[16*M] AL;u32 t[M] AL;}Mat;static u32 Tu[M] AL,Tv[N] AL;
void dk_init(void){for(int t=0;t<NTAG;t++){u8 b[136]={1,136,1,0},*p=b+7;int n=strlen(NET),m=strlen(TAG[t]),l=8*(n+m+36);b[4]=2;b[5]=l>>8;b[6]=l;memcpy(p,NET,n);memcpy(p+n,"/K/",3);memcpy(p+n+3,TAG[t],m);p[n+3+m]='/';memcpy(p+n+m+4,ID,32);memset(PRE[t],0,200);memcpy(PRE[t],b,136);kec1(PRE[t]);}
 u32 w[M+N];O(tT,w,sizeof w,w,0);for(int i=0;i<M;i++)Tu[i]=w[i]&0x1fffff;for(int i=0;i<N;i++)Tv[i]=w[M+i]&0x7ffffff;
 HN[0]=N1[31]-1;HW[0]=W1[255]-1;for(int l=0;l<8;l++)for(int i=0;i<1<<l;i++){HW[(1<<l)+i]=W1[((2*i+1)<<(7-l))-1]-1;if(l<5)HN[(1<<l)+i]=N1[((2*i+1)<<(4-l))-1]-1;}for(int i=0;i<M;i++)BW[i&3][i>>2]=(HW[i>>2]>>8*(i&3))^128;}
// every entry point: MXCSR = 0x1fbf, against Intel's MXCSR-dependent timing of vector multiplications; stack wiped after
NI void wipe(int n){u8 b[n];if(MUT!=10)memset(b,0,sizeof b);__asm__ volatile(""::"r"(b):"memory");}
#ifdef __SSE2__
#define API(n,x) {unsigned c_=_mm_getcsr();_mm_setcsr(0x1fbf);_mm_lfence();x;wipe(n);_mm_lfence();_mm_setcsr(c_);}
#else
#define API(n,x) {x;wipe(n);}
#endif
#ifdef HOOK
static i32 HL_[N],HR_[M];
#endif
NI void key_(Key*k,const u8*dk){u32 x[M+96] AL;i32 s[M] AL;memcpy(k->dk,dk,32);O8(tS,x,sizeof x,dk,32);nar(s,x);fwdn(k->s,s);}
static void name(u8*a,const Key*k){u8 t[48];memcpy(t,k->dk,32);memcpy(t+32,a,16);if(MUT==5)memset(t,0,32);O(tG,a+16,32,t,48);}
NI void xp(Mat*x,const u8*a){u32 w[5*M] AL;O8(tX,w,sizeof w,a,MUT==6?0:48);fwd16(x->A,w);for(int i=0;i<M;i++)x->t[i]=w[4*M+i]&0xfffff;}
NI void addr(u32*restrict b,const Key*k,const Mat*x,const u8*a){u32 w[4*M+96] AL,e[M] AL;u8 t[80];i16 y[4*M] AL;memcpy(t,k->dk,32);memcpy(t+32,a,48);O8(tE,w,sizeof w,t,80);wide(e,w,M);mulAs(y,x->A,k->s);inv4(b,y);for(int i=0;i<M;i++)b[i]=(b[i]+e[i]+x->t[i])>>20;}
// P = mu | ad | d | sg | h
NI void enc(u32*restrict u,u32*restrict v,const Mat*x,const u32*restrict b,const u8*P){u32 g[6336] AL,e[M+N] AL;i32 r[M] AL;i16 R[4*M] AL,y[4*M] AL;u8 w[N+64],Q[144];memcpy(Q,P,144);if(MUT==3)memset(Q+32,0,32);if(MUT==4)memset(Q+64,0,48);if(MUT==7)memset(Q+112,0,32);
 O8(tC,g,sizeof g,Q,144);nar(r,g);wide(e,g+M+96,M+N);
#ifdef HOOK
 memcpy(HR_,r,sizeof r);
#endif
 fwdn(R,r);mulrA(y,x->A,R);inv4(u,y);for(int i=0;i<M;i++)u[i]=(u[i]+e[i]+Tu[i])>>21;
 for(int i=0;i<M;i++)r[i]=(b[i]<<20)+(1u<<19)-x->t[i];fwd4(y,(u32*)r);dot(v,y,R);encode(w,P);for(int i=0;i<N;i++)v[i]=((v[i]+e[M+i]+Tv[i])>>27)^(u32)w[i]<<4;}
static void mask(u8*o,const u8*in,const u8*P){u8 m[16];O(tM,m,16,P,MUT==3?32:64);for(int i=0;i<16;i++)o[i]=in[i]^m[i];}
NI void addr_(u8*ad,const Key*k,const u8*d){Mat x;u32 b[M] AL;memcpy(ad,d,16);name(ad,k);xp(&x,ad);addr(b,k,&x,ad);pk(ad+48,b,12,M);} // ad = d | sg | ek
static void dk_k(u8*K,const u8*P,const u8*cx,int n){u8 t[144+n];memcpy(t,P,144);memcpy(t+144,cx,n);O(tK,K,32,t,144+n);}
NI int enc_(u8*c,u8*P,const u8*adr,const u8*mu,const u8*ad){if(MUT!=8&&(mu[30]>>7|mu[31]))return 0;Mat x;u32 b[M] AL,u[M] AL,v[N] AL;memcpy(P,mu,32);memcpy(P+32,ad,32);memcpy(P+64,adr,48);O(tH,P+112,32,adr+48,LB);xp(&x,adr);unp(b,adr+48,12,M);enc(u,v,&x,b,P);pk(c,u,11,M);pk(c+LU,v,5,N);mask(c+LU+LV,adr,P);return 1;}
NI void lift(i16*y,u32*restrict u,u32*restrict v,const u8*c){u32 t[M] AL;unp(u,c,11,M);unp(v,c+LU,5,N);for(int i=0;i<M;i++)t[i]=(u[i]<<21)+(1u<<20)-Tu[i];fwd4(y,t);}
static void head(u8*P,const i16*y,const u32*v,const Key*k,const u8*c,const u8*ad){u32 z[N] AL;i32 LAM[N] AL;dot(z,y,k->s);for(int i=0;i<N;i++){u32 t=(v[i]<<27)+(1u<<26)-Tv[i]-z[i],s=(i32)t>>31;LAM[i]=(i32)((1u<<30)-((t^s)-s))>>10;}
#ifdef HOOK
 memcpy(HL_,LAM,sizeof LAM);
#endif
 decode(P,LAM);memcpy(P+32,ad,32);mask(P+64,c+LU+LV,P);name(P+64,k);}
NI int dec_(u8*P,const Key*k,const u8*c,const u8*ad){Mat x;u32 u[M] AL,v[N] AL,b[M] AL,u2[M] AL,v2[N] AL,f=0;i16 y[4*M] AL;u8 ek[LB];lift(y,u,v,c);head(P,y,v,k,c,ad);
 xp(&x,P+64);addr(b,k,&x,P+64);pk(ek,b,12,M);O(tH,P+112,32,ek,LB);enc(u2,v2,&x,b,P);
 if(MUT!=1&&MUT!=9)for(int i=0;i<M;i++)f|=u[i]^u2[i];if(MUT!=2&&MUT!=9)for(int i=0;i<N;i++)f|=v[i]^v2[i];u8 ok=(f-1)>>31,m=-ok;
#ifndef NOZERO
 for(int i=0;i<144;i++)P[i]&=m;
#endif
 return ok;}
void dk_key(Key*k,const u8*dk)API(16000,key_(k,dk))
void dk_addr(u8*a,const Key*k,const u8*d)API(116000,addr_(a,k,d))
static __attribute__((unused)) int dk_enc(u8*c,u8*P,const u8*a,const u8*mu,const u8*ad){int r;API(150000,r=enc_(c,P,a,mu,ad))return r;}
static __attribute__((unused)) int dk_dec(u8*P,const Key*k,const u8*c,const u8*ad){int r;API(150000,r=dec_(P,k,c,ad))return r;}
// Dec: o = d | mu | K, zero on reject; cx(w, d) writes 32 B in constant time, or is null. dk_enc, dk_dec, dk_k and P are static inner parts, for tests.
NI int open_(u8*o,const Key*k,const u8*c,const u8*ad,void(*cx)(u8*,const u8*)){u8 P[144],w[32];int r=dec_(P,k,c,ad);if(cx)cx(w,P+64);dk_k(o+48,P,w,cx?32:0);memcpy(o,P+64,16);memcpy(o+16,P,32);for(int i=48;i<80;i++)o[i]&=-r;return r;}
int dk_open(u8*o,const Key*k,const u8*c,const u8*ad,void(*cx)(u8*,const u8*)){int r;API(151000,r=open_(o,k,c,ad,cx))return r;}
// Enc: c and K; cx is 32 B or null.
NI int seal_(u8*c,u8*K,const u8*a,const u8*mu,const u8*ad,const u8*cx){u8 P[144];int r=enc_(c,P,a,mu,ad);if(r)dk_k(K,P,cx?cx:P,cx?32:0);return r;}
int dk_seal(u8*c,u8*K,const u8*a,const u8*mu,const u8*ad,const u8*cx){int r;API(151000,r=seal_(c,K,a,mu,ad,cx))return r;}
