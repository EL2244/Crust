// avx2.h: the 512-bit calls used, on two 256-bit halves (AVX2 only)
#pragma once
#include <immintrin.h>
#include <stdint.h>
#include <string.h>
#define A_ static inline __attribute__((always_inline))
typedef __m256i Y; struct alignas(64) V2{Y a,b; long long&operator[](int i){return ((long long*)this)[i];}};
#define __m512i V2
#define B2(n,f) A_ V2 n(V2 x,V2 y){return{f(x.a,y.a),f(x.b,y.b)};}
B2(operator^,_mm256_xor_si256) B2(operator&,_mm256_and_si256) B2(operator|,_mm256_or_si256) B2(operator+,_mm256_add_epi64) B2(operator-,_mm256_sub_epi64)
A_ V2 operator*(V2 x,V2 y){return{x.a*y.a,x.b*y.b};} A_ V2 operator~(V2 x){return{~x.a,~x.b};} A_ V2&operator^=(V2&x,V2 y){return x=x^y;} A_ V2&operator&=(V2&x,V2 y){return x=x&y;} A_ V2&operator|=(V2&x,V2 y){return x=x|y;}
B2(z_xor_si512,_mm256_xor_si256) B2(z_and_si512,_mm256_and_si256) B2(z_or_si512,_mm256_or_si256) B2(z_andnot_si512,_mm256_andnot_si256) B2(z_shuffle_epi8,_mm256_shuffle_epi8) B2(z_add_epi32,_mm256_add_epi32) B2(z_add_epi64,_mm256_add_epi64) B2(z_sub_epi64,_mm256_sub_epi64)
B2(z_unpacklo_epi8,_mm256_unpacklo_epi8) B2(z_unpackhi_epi8,_mm256_unpackhi_epi8) B2(z_unpacklo_epi32,_mm256_unpacklo_epi32) B2(z_unpackhi_epi32,_mm256_unpackhi_epi32) B2(z_unpacklo_epi64,_mm256_unpacklo_epi64) B2(z_unpackhi_epi64,_mm256_unpackhi_epi64) B2(z_adds_epu8,_mm256_adds_epu8) B2(z_min_epu8,_mm256_min_epu8) B2(z_sub_epi8,_mm256_sub_epi8)
A_ V2 d2(Y x){return{x,x};} A_ V2 z_set1_epi64(uint64_t x){return d2(_mm256_set1_epi64x(x));} A_ V2 z_set1_epi32(uint32_t x){return d2(_mm256_set1_epi32(x));} A_ V2 z_set1_epi16(short x){return d2(_mm256_set1_epi16(x));} A_ V2 z_set1_epi8(char x){return d2(_mm256_set1_epi8(x));} A_ V2 z_setzero_si512(){return d2(_mm256_setzero_si256());}
A_ V2 z_broadcast_i32x4(__m128i x){return d2(_mm256_broadcastsi128_si256(x));} A_ V2 z_set4_epi32(int d,int c,int b,int a){return d2(_mm256_setr_epi32(a,b,c,d,a,b,c,d));}
A_ V2 z_setr_epi64(long a,long b,long c,long d,long e,long f,long g,long h){return{_mm256_setr_epi64x(a,b,c,d),_mm256_setr_epi64x(e,f,g,h)};}
#define z_setr_epi32(a,b,c,d,e,f,g,h,...) V2{_mm256_setr_epi32(a,b,c,d,e,f,g,h),_mm256_setr_epi32(__VA_ARGS__)}
A_ V2 z_loadu_si512(const void*p){return{_mm256_loadu_si256((const Y*)p),_mm256_loadu_si256((const Y*)p+1)};} A_ V2 z_load_si512(const void*p){return z_loadu_si512(p);} A_ void z_storeu_si512(void*p,V2 x){_mm256_storeu_si256((Y*)p,x.a);_mm256_storeu_si256((Y*)p+1,x.b);} A_ void z_store_si512(void*p,V2 x){z_storeu_si512(p,x);} A_ void z_stream_si512(void*p,V2 x){_mm256_stream_si256((Y*)p,x.a);_mm256_stream_si256((Y*)p+1,x.b);}
#define S2_(n,f) A_ V2 n(V2 x,int r){return{f(x.a,r),f(x.b,r)};}
S2_(z_srli_epi64,_mm256_srli_epi64) S2_(z_slli_epi64,_mm256_slli_epi64) S2_(z_slli_epi16,_mm256_slli_epi16) S2_(z_srli_epi16,_mm256_srli_epi16)
A_ Y yrol(Y x,int r){return r==0?x:r==8?_mm256_shuffle_epi8(x,_mm256_setr_epi8(7,0,1,2,3,4,5,6,15,8,9,10,11,12,13,14,7,0,1,2,3,4,5,6,15,8,9,10,11,12,13,14)):r==56?_mm256_shuffle_epi8(x,_mm256_setr_epi8(1,2,3,4,5,6,7,0,9,10,11,12,13,14,15,8,1,2,3,4,5,6,7,0,9,10,11,12,13,14,15,8)):_mm256_slli_epi64(x,r)|_mm256_srli_epi64(x,64-r);}
A_ Y yror(Y x,int r){return r==16?_mm256_shuffle_epi8(x,_mm256_setr_epi8(2,3,0,1,6,7,4,5,10,11,8,9,14,15,12,13,2,3,0,1,6,7,4,5,10,11,8,9,14,15,12,13)):r==8?_mm256_shuffle_epi8(x,_mm256_setr_epi8(1,2,3,0,5,6,7,4,9,10,11,8,13,14,15,12,1,2,3,0,5,6,7,4,9,10,11,8,13,14,15,12)):_mm256_srli_epi32(x,r)|_mm256_slli_epi32(x,32-r);}
A_ Y ysra(Y x,int r){Y s=_mm256_cmpgt_epi64(_mm256_setzero_si256(),x); return r==63?s:_mm256_srli_epi64(x,r)|_mm256_slli_epi64(s,64-r);} A_ Y yrv(Y x,Y r){return _mm256_sllv_epi64(x,r)|_mm256_srlv_epi64(x,_mm256_set1_epi64x(64)-r);}
S2_(z_rol_epi64,yrol) S2_(z_ror_epi32,yror) S2_(z_srai_epi64,ysra) B2(z_rolv_epi64,yrv)
A_ Y yt(Y a,Y b,Y c,int i){switch(i){case 0x96:return a^b^c; case 0xd2:return a^_mm256_andnot_si256(b,c); case 0xea:return a&b|c; case 0xca:return c^(a&(b^c)); case 0x28:return (a^b)&c; case 0xe8:return a^((a^b)&(a^c));} Y r=a^a; for(int k=0;k<8;k++)if(i>>k&1)r|=(k&4?a:~a)&(k&2?b:~b)&(k&1?c:~c); return r;}
A_ V2 z_ternarylogic_epi64(V2 a,V2 b,V2 c,int i){return{yt(a.a,b.a,c.a,i),yt(a.b,b.b,c.b,i)};}
A_ Y ym32(uint32_t m){Y b=_mm256_set1_epi64x(0x8040201008040201ULL); return _mm256_cmpeq_epi8(_mm256_shuffle_epi8(_mm256_set1_epi32(m),_mm256_setr_epi64x(0,0x0101010101010101ULL,0x0202020202020202ULL,0x0303030303030303ULL))&b,b);} A_ V2 m64(uint64_t m){return{ym32(m),ym32(m>>32)};}
A_ Y ym4(int m){Y b=_mm256_setr_epi64x(1,2,4,8); return _mm256_cmpeq_epi64(_mm256_set1_epi64x(m)&b,b);} A_ V2 m8(int m){return{ym4(m),ym4(m>>4)};}
A_ V2 sel(V2 m,V2 a,V2 b){return a^(m&(a^b));}
A_ V2 z_maskz_mov_epi8(uint64_t m,V2 a){return m64(m)&a;} A_ V2 z_maskz_set1_epi8(uint64_t m,char c){return m64(m)&z_set1_epi8(c);} A_ V2 z_mask_mov_epi8(V2 s,uint64_t m,V2 a){return sel(m64(m),s,a);} A_ V2 z_mask_blend_epi8(uint64_t m,V2 a,V2 b){return sel(m64(m),a,b);} A_ V2 z_maskz_shuffle_epi8(uint64_t m,V2 a,V2 i){return m64(m)&z_shuffle_epi8(a,i);}
A_ V2 z_mask_mov_epi64(V2 s,int m,V2 a){return sel(m8(m),s,a);} A_ V2 z_mask_or_epi64(V2 s,int m,V2 a,V2 b){return sel(m8(m),s,a|b);} A_ V2 z_mask_blend_epi64(int m,V2 a,V2 b){return sel(m8(m),a,b);} A_ V2 z_mask_xor_epi64(V2 s,int m,V2 a,V2 b){return sel(m8(m),s,a^b);} A_ V2 z_maskz_xor_epi64(int m,V2 a,V2 b){return m8(m)&(a^b);} A_ V2 z_maskz_set1_epi64(int m,uint64_t x){return m8(m)&z_set1_epi64(x);} A_ V2 z_maskz_mov_epi64(int m,V2 a){return m8(m)&a;}
A_ void z_mask_store_epi64(void*p,int m,V2 x){if((m&255)==255)z_storeu_si512(p,x); else{V2 k=m8(m); _mm256_maskstore_epi64((long long*)p,k.a,x.a);_mm256_maskstore_epi64((long long*)p+4,k.b,x.b);}}
A_ V2 z_maskz_loadu_epi8(uint64_t m,const void*p){return m64(m)&z_loadu_si512(p);}
A_ uint64_t z_test_epi8_mask(V2 a,V2 b){V2 t=a&b; Y z=_mm256_setzero_si256(); return ~((uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(t.a,z))|(uint64_t)(uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(t.b,z))<<32);}
A_ uint32_t z_test_epi16_mask(V2 a,V2 b){V2 t=a&b; Y z=_mm256_setzero_si256(); return ~_mm256_movemask_epi8(_mm256_permute4x64_epi64(_mm256_packs_epi16(_mm256_cmpeq_epi16(t.a,z),_mm256_cmpeq_epi16(t.b,z)),0xd8));}
A_ int z_test_epi64_mask(V2 a,V2 b){V2 t=a&b; Y z=_mm256_setzero_si256(); return 255^(_mm256_movemask_pd((__m256d)_mm256_cmpeq_epi64(t.a,z))|_mm256_movemask_pd((__m256d)_mm256_cmpeq_epi64(t.b,z))<<4);}
A_ int z_testn_epi32_mask(V2 a,V2 b){V2 t=a&b; Y z=_mm256_setzero_si256(); return _mm256_movemask_ps((__m256)_mm256_cmpeq_epi32(t.a,z))|_mm256_movemask_ps((__m256)_mm256_cmpeq_epi32(t.b,z))<<8;}
#define z_ternarylogic_epi32 z_ternarylogic_epi64
#define P2 _mm256_permute2x128_si256
A_ V2 z_shuffle_i64x2(V2 a,V2 b,int i){return i==0x88?V2{P2(a.a,a.b,0x20),P2(b.a,b.b,0x20)}:i==0xdd?V2{P2(a.a,a.b,0x31),P2(b.a,b.b,0x31)}:i==0x44?V2{a.a,b.a}:V2{a.b,b.b};}
#define z_shuffle_i32x4 z_shuffle_i64x2
A_ Y z_castsi512_si256(V2 a){return a.a;} A_ __m128i z_castsi512_si128(V2 a){return _mm256_castsi256_si128(a.a);} A_ Y z_extracti64x4_epi64(V2 a,int i){return i?a.b:a.a;}
A_ V2 z_cvtepu8_epi16(Y a){return{_mm256_cvtepu8_epi16(_mm256_castsi256_si128(a)),_mm256_cvtepu8_epi16(_mm256_extracti128_si256(a,1))};} A_ V2 z_cvtepu16_epi64(__m128i a){return{_mm256_cvtepu16_epi64(a),_mm256_cvtepu16_epi64(_mm_srli_si128(a,8))};}
#define z_i64gather_epi64(i,p,s) V2{_mm256_i64gather_epi64((const long long*)(p),(i).a,s),_mm256_i64gather_epi64((const long long*)(p),(i).b,s)}
