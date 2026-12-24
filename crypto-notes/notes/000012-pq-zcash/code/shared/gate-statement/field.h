// GF(2^128) arithmetic on 8 lanes and the SHA-256 transcript compression.
#include <immintrin.h>
#include <x86intrin.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <algorithm>
#include <vector>
typedef uint64_t u64; typedef __m512i Z; typedef __m128i K;
#define IN static inline __attribute__((always_inline))
#define X3(a,b,c) _mm512_ternarylogic_epi64(a,b,c,0x96)
#define CL(a,b,i) _mm512_clmulepi64_epi128(a,b,i)
#define GA(x,A) _mm512_gf2p8affine_epi64_epi8(x,A,0)
#define BQ(x) _mm512_set1_epi64(x)
IN K kred(K lo,K mid,K hi){K P=_mm_set_epi64x(0,0x87);mid^=_mm_clmulepi64_si128(hi,P,1);hi^=_mm_srli_si128(mid,8);
 return lo^_mm_slli_si128(mid,8)^_mm_clmulepi64_si128(hi,P,0);}
IN K mul(K a,K b){return kred(_mm_clmulepi64_si128(a,b,0),_mm_clmulepi64_si128(a,b,1)^_mm_clmulepi64_si128(a,b,16),_mm_clmulepi64_si128(a,b,17));}
IN K mul2(K a,K b,K c,K d){return kred(_mm_clmulepi64_si128(a,b,0)^_mm_clmulepi64_si128(c,d,0),_mm_clmulepi64_si128(a,b,1)^_mm_clmulepi64_si128(a,b,16)^_mm_clmulepi64_si128(c,d,1)^_mm_clmulepi64_si128(c,d,16),_mm_clmulepi64_si128(a,b,17)^_mm_clmulepi64_si128(c,d,17));}
struct K8{Z l,h;};
IN K8 operator^(K8 a,K8 b){return {a.l^b.l,a.h^b.h};}
IN K8 bc(K r){return {BQ(r[0]),BQ(r[1])};}
IN K get(const K8&a,int i){return _mm_set_epi64x(((const u64*)&a.h)[i],((const u64*)&a.l)[i]);}
IN void put(K8&a,int i,K v){((u64*)&a.l)[i]=v[0];((u64*)&a.h)[i]=v[1];}
struct W8{Z le,lo,me,mo,he,ho;};
IN W8 wm(K8 a,K8 b){Z s=a.l^a.h,t=b.l^b.h;return {CL(a.l,b.l,0),CL(a.l,b.l,17),CL(s,t,0),CL(s,t,17),CL(a.h,b.h,0),CL(a.h,b.h,17)};}
IN W8 operator^(W8 a,W8 b){return {a.le^b.le,a.lo^b.lo,a.me^b.me,a.mo^b.mo,a.he^b.he,a.ho^b.ho};}
#define SL _mm512_slli_epi64
#define SR _mm512_srli_epi64
IN K8 red(W8 w){Z me=X3(w.me,w.le,w.he),mo=X3(w.mo,w.lo,w.ho);
 Z w0=_mm512_unpacklo_epi64(w.le,w.lo),w1=_mm512_unpackhi_epi64(w.le,w.lo),m0=_mm512_unpacklo_epi64(me,mo),m1=_mm512_unpackhi_epi64(me,mo),w2=_mm512_unpacklo_epi64(w.he,w.ho),w3=_mm512_unpackhi_epi64(w.he,w.ho);
 w2=X3(w2,m1,SR(w3,62))^SR(w3,57); // top bit of w3 is 0
 Z l=X3(X3(w0,w2,SL(w2,1)),SL(w2,2),SL(w2,7));
 Z h=X3(X3(w1,m0,w3),_mm512_shldi_epi64(w3,w2,1),_mm512_shldi_epi64(w3,w2,2))^_mm512_shldi_epi64(w3,w2,7);
 return {l,h};}
IN K8 mul8(K8 a,K8 b){return red(wm(a,b));}
struct A3{Z l,m,h;};
IN void mac(A3&c,K8 a,K8 b){Z s=a.l^a.h,t=b.l^b.h;c.l=X3(c.l,CL(a.l,b.l,0),CL(a.l,b.l,17));c.m=X3(c.m,CL(s,t,0),CL(s,t,17));c.h=X3(c.h,CL(a.h,b.h,0),CL(a.h,b.h,17));}
IN K hx(Z a){__m256i t=_mm512_castsi512_si256(a)^_mm512_extracti64x4_epi64(a,1);return _mm256_castsi256_si128(t)^_mm256_extracti128_si256(t,1);}
IN K fin(A3 c){return kred(hx(c.l),hx(X3(c.m,c.l,c.h)),hx(c.h));}
static const A3 A0={};
alignas(64) static const uint32_t KS[64]={0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2};
struct FS{K s0,s1;u64 n;};
// SHA-256 compression (SHA-NI, no byte swap); the upper vector state is cleared first
static __attribute__((noinline)) K sha(FS&f,K m0,K m1,K m2,K m3){_mm256_zeroupper();
K a=f.s0,b=f.s1,m[4]={m0,m1,m2,m3};
 #pragma GCC unroll 16
 for(int i=0;i<16;i++){K t=_mm_add_epi32(m[i&3],((const K*)KS)[i]);b=_mm_sha256rnds2_epu32(b,a,t);a=_mm_sha256rnds2_epu32(a,b,_mm_shuffle_epi32(t,0x0E));
  if(i<12)m[i&3]=_mm_sha256msg2_epu32(_mm_add_epi32(_mm_sha256msg1_epu32(m[i&3],m[(i+1)&3]),_mm_alignr_epi8(m[(i+3)&3],m[(i+2)&3],4)),m[(i+3)&3]);}
 f.s0=_mm_add_epi32(f.s0,a);f.s1=_mm_add_epi32(f.s1,b);f.n++;return f.s0;}
IN K ch2(FS&f,K a,K b){return sha(f,a,b,_mm_set_epi64x(0,f.n),_mm_setzero_si128());}
