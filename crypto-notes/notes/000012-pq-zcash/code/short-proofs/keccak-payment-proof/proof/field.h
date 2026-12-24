// GF(2^128) arithmetic, eight lanes at a time, and the Keccak constants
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
static const u64 RC[24]={0x1,0x8082,0x800000000000808a,0x8000000080008000,0x808b,0x80000001,0x8000000080008081,0x8000000000008009,0x8a,0x88,0x80008009,0x8000000a,0x8000808b,0x800000000000008b,0x8000000000008089,0x8000000000008003,0x8000000000008002,0x8000000000000080,0x800a,0x800000008000000a,0x8000000080008081,0x8000000000008080,0x80000001,0x8000000080008008};
static const int RHO[25]={0,1,62,28,27,36,44,6,55,20,3,10,43,25,39,41,45,15,21,8,18,2,61,56,14};
#define PI(x,y) ((y)+5*((2*(x)+3*(y))%5))
