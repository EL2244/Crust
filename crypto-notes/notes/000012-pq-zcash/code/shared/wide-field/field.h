// Arithmetic in F_p, in Montgomery form, for p = 2^254 + c, the smaller Pasta prime. It is the modulus of both the circuits and the lattice commitments (p = 1 mod 128, so X^64+1 splits into 64 slots)
#pragma once
#include <immintrin.h>
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <cstring>
#include <cmath>
#include <vector>
#include <chrono>
#include <openssl/sha.h>
typedef unsigned long long u64; typedef unsigned __int128 u128; typedef long long i64;
static inline double now(){return std::chrono::duration<double>(std::chrono::steady_clock::now().time_since_epoch()).count();}
struct F{u64 l[4];};
static const u64 P0=0x992d30ed00000001ULL,P1=0x224698fc094cf91bULL,P3=0x4000000000000000ULL,PI=0x992d30ecffffffffULL;
static const F F0={{0,0,0,0}},F1={{0x34786d38fffffffdULL,0x992c350be41914adULL,0xffffffffffffffffULL,0x3fffffffffffffffULL}},R2={{0x8c78ecb30000000fULL,0xd7d30dbd8b0de0e7ULL,0x7797a99bc3c95d18ULL,0x096d41af7b9cb714ULL}};
static inline bool operator==(const F&a,const F&b){return !((a.l[0]^b.l[0])|(a.l[1]^b.l[1])|(a.l[2]^b.l[2])|(a.l[3]^b.l[3]));}
static inline bool operator!=(const F&a,const F&b){return !(a==b);}
static inline F csub(u64 a,u64 b,u64 c,u64 d){F s;unsigned char w=_subborrow_u64(0,a,P0,&s.l[0]);w=_subborrow_u64(w,b,P1,&s.l[1]);w=_subborrow_u64(w,c,0,&s.l[2]);w=_subborrow_u64(w,d,P3,&s.l[3]);F o;o.l[0]=w?a:s.l[0];o.l[1]=w?b:s.l[1];o.l[2]=w?c:s.l[2];o.l[3]=w?d:s.l[3];return o;}
#ifdef FASTMUL
#include "field_asm.h"
#else
static inline F operator+(const F&a,const F&b){u64 t0,t1,t2,t3;unsigned char c=_addcarry_u64(0,a.l[0],b.l[0],&t0);c=_addcarry_u64(c,a.l[1],b.l[1],&t1);c=_addcarry_u64(c,a.l[2],b.l[2],&t2);_addcarry_u64(c,a.l[3],b.l[3],&t3);return csub(t0,t1,t2,t3);}
static inline F operator-(const F&a,const F&b){F t;unsigned char c=_subborrow_u64(0,a.l[0],b.l[0],&t.l[0]);c=_subborrow_u64(c,a.l[1],b.l[1],&t.l[1]);c=_subborrow_u64(c,a.l[2],b.l[2],&t.l[2]);c=_subborrow_u64(c,a.l[3],b.l[3],&t.l[3]);u64 m=-(u64)c;c=_addcarry_u64(0,t.l[0],P0&m,&t.l[0]);c=_addcarry_u64(c,t.l[1],P1&m,&t.l[1]);c=_addcarry_u64(c,t.l[2],0,&t.l[2]);_addcarry_u64(c,t.l[3],P3&m,&t.l[3]);return t;}
#endif
static inline F operator-(const F&a){return F0-a;}
static inline void wide(u64*t,const F&a,const F&b){u128 c;
 c=(u128)a.l[0]*b.l[0];t[0]=c;c=(c>>64)+(u128)a.l[1]*b.l[0];t[1]=c;c=(c>>64)+(u128)a.l[2]*b.l[0];t[2]=c;c=(c>>64)+(u128)a.l[3]*b.l[0];t[3]=c;t[4]=c>>64;
#pragma GCC unroll 3
 for(int i=1;i<4;i++){c=(u128)a.l[0]*b.l[i]+t[i];t[i]=c;c=(c>>64)+(u128)a.l[1]*b.l[i]+t[i+1];t[i+1]=c;c=(c>>64)+(u128)a.l[2]*b.l[i]+t[i+2];t[i+2]=c;c=(c>>64)+(u128)a.l[3]*b.l[i]+t[i+3];t[i+3]=c;t[i+4]=c>>64;}}
static inline F mred(u64*t){u64 k=0; // t < p*2^256
#pragma GCC unroll 4
 for(int i=0;i<4;i++){u64 m=t[i]*PI;u128 c=((u128)m*P0+t[i])>>64;c+=(u128)m*P1+t[i+1];t[i+1]=c;c>>=64;c+=t[i+2];t[i+2]=c;c>>=64;c+=(u128)t[i+3]+(m<<62);t[i+3]=c;c>>=64;c+=(u128)t[i+4]+(m>>2)+k;t[i+4]=c;k=c>>64;}
 return csub(t[4],t[5],t[6],t[7]);}
#ifndef FASTMUL
static inline F operator*(const F&a,const F&b){u64 t[8];wide(t,a,b);return mred(t);}
static inline F sqr(const F&a){return a*a;}
struct Acc{u64 t[9];Acc(){memset(t,0,72);} // lazy sum of products
 inline void mac(const F&a,const F&b){u64 w[8];wide(w,a,b);unsigned char c=0;
#pragma GCC unroll 8
  for(int i=0;i<8;i++)c=_addcarry_u64(c,t[i],w[i],&t[i]);t[8]+=c;}
 F red()const{u64 lo[8]={t[0],t[1],t[2],t[3],0,0,0,0};F a=mred(lo);F h={{t[4],t[5],t[6],t[7]&(P3-1)}},x={{t[7]>>62|t[8]<<2,0,0,0}},y={{0,0,0,P3}};return a+h+x*(y*R2);}};
#endif
static inline __attribute__((always_inline)) F& operator+=(F&a,const F&b){a=a+b;return a;} static inline __attribute__((always_inline)) F& operator-=(F&a,const F&b){a=a-b;return a;} static inline F& operator*=(F&a,const F&b){a=a*b;return a;}
static inline F fu(u64 x){F a={{x,0,0,0}};return a*R2;} static inline F fi(i64 x){return x<0?-fu(-(u64)x):fu(x);}
static inline F raw(u64 x){F a={{x,0,0,0}};return a;} // the element x/2^256
static inline F fpow(F a,const u64*e,int n){F r=F1;for(int i=n*64-1;i>=0;i--){r=sqr(r);if(e[i/64]>>(i%64)&1)r=r*a;}return r;}
static inline F fpow(F a,u64 e){F r=F1;for(;e;e>>=1){if(e&1)r=r*a;a=sqr(a);}return r;}
static inline F inv(const F&a){u64 e[4]={P0-2,P1,0,P3};return fpow(a,e,4);}
static inline F hashF(const char*tag,u64 i){unsigned char b[64]={0},h[32];strncpy((char*)b,tag,48);memcpy(b+48,&i,8);SHA256(b,64,h);F a;memcpy(a.l,h,32);a.l[3]&=P3-1;return a;} // uniform below 2^254
// element <-> 32 centred byte cells of its Montgomery word m: sum 256^b s_b = m
static inline __attribute__((always_inline)) void el2cells(int8_t*s,const F&a){const u64 O=0x8080808080808080ULL;u64 t[4];unsigned char c=0;for(int i=0;i<4;i++){c=_addcarry_u64(c,a.l[i],O,&t[i]);t[i]^=O;}memcpy(s,t,32);}
void*hugeal(size_t b);
template<class T> static T* al(size_t n){if(n*sizeof(T)>=32768)return (T*)hugeal(n*sizeof(T));T*p=(T*)aligned_alloc(64,(n*sizeof(T)+63)/64*64+64);memset((void*)p,0,n*sizeof(T));return p;}
