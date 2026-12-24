// vector_layer.h (forced include): the 512-bit layer on four 128-bit registers; needs SSE4.1 and PCLMUL only. Y = widest native vector
#include <immintrin.h>
#include <stdint.h>
#include <string.h>
#define PORT 1
#define PI_A static inline __attribute__((always_inline))
#define Q4 _Pragma("GCC unroll 4") for(int k=0;k<4;k++)
#define Q8 _Pragma("GCC unroll 8") for(int k=0;k<8;k++)
typedef long long ll;typedef __m128i H_;struct PV{H_ q[4];ll&operator[](int i){return((ll*)q)[i];}ll operator[](int i)const{return((ll*)q)[i];}};
#define OP2(n,e) PI_A PV n(const PV&A,const PV&B){PV r;Q4{H_ a=A.q[k],b=B.q[k];r.q[k]=e;}return r;}
#define OP1(n,e) template<int i>PI_A PV n(const PV&A){PV r;Q4{H_ a=A.q[k];r.q[k]=e;}return r;}
#define OPI(n,e) PI_A PV n(const PV&A,int i){PV r;Q4{H_ a=A.q[k];r.q[k]=e;}return r;}
OP2(operator^,a^b)OP2(operator|,a|b)OP2(operator&,a&b)OP2(operator+,a+b)OP2(p_a32,_mm_add_epi32(a,b))OP2(p_a8,_mm_add_epi8(a,b))OP2(p_ul,_mm_unpacklo_epi64(a,b))OP2(p_uh,_mm_unpackhi_epi64(a,b))OP2(p_sh8,_mm_shuffle_epi8(a,b))OP2(p_mul,a*b)
template<int i>OP2(p_cl,_mm_clmulepi64_si128(a,b,i))template<int i>OP2(p_shld,_mm_slli_epi64(a,i)|_mm_srli_epi64(b,64-i))template<int i>OP2(p_shrd,_mm_srli_epi64(a,i)|_mm_slli_epi64(b,64-i))OP2(p_b32,_mm_blend_epi16(a,b,0xcc))
OP1(p_bsl,_mm_slli_si128(a,i))OP1(p_bsr,_mm_srli_si128(a,i))OP1(p_s32,_mm_shuffle_epi32(a,i))OP1(p_ror,i==16?_mm_shuffle_epi8(a,_mm_set_epi64x(0x0d0c0f0e09080b0a,0x0504070601000302)):i==8?_mm_shuffle_epi8(a,_mm_set_epi64x(0x0c0f0e0d080b0a09,0x0407060500030201)):_mm_srli_epi32(a,i)|_mm_slli_epi32(a,32-i))OP1(p_sra,_mm_shuffle_epi32(_mm_srai_epi32(a,31),0xf5))
OPI(p_sl,_mm_slli_epi64(a,i))OPI(p_sr,_mm_srli_epi64(a,i))OPI(p_sl32,_mm_slli_epi32(a,i))OPI(p_sr32,_mm_srli_epi32(a,i))
PI_A PV p_bc(H_ a){return{a,a,a,a};}PI_A PV operator~(const PV&a){return a^p_bc(_mm_set1_epi8(-1));}PI_A PV operator+(const PV&a,ll b){return a+p_bc(_mm_set1_epi64x(b));}PI_A PV&operator^=(PV&a,const PV&b){return a=a^b;}PI_A PV&operator|=(PV&a,const PV&b){return a=a|b;}template<class T>PI_A PV&operator+=(PV&a,T b){return a=a+b;}
PI_A PV p_set(ll a,ll b,ll c,ll d,ll e,ll f,ll g,ll h){return{H_{a,b},H_{c,d},H_{e,f},H_{g,h}};}template<int i>PI_A PV p_sx(const PV&a,const PV&b){return{a.q[i&3],a.q[i>>2&3],b.q[i>>4&3],b.q[i>>6]};}template<int i>PI_A PV p_t3(const PV&a,const PV&b,const PV&c){static_assert(i==0x96||i==0xf8);return i==0x96?a^b^c:a|b&c;}
PI_A PV p_ld(const void*p){PV r;Q4 r.q[k]=_mm_loadu_si128((H_*)p+k);return r;}PI_A void p_st(void*p,const PV&a){Q4 _mm_storeu_si128((H_*)p+k,a.q[k]);}PI_A PV p_in(PV a,H_ b,int i){a.q[i]=b;return a;}
PI_A PV p_ga(int m,const PV&i,const void*p){PV r;Q4 r.q[k]=H_{m>>2*k&1?((ll*)p)[i.q[k][0]]:0,m>>2*k&2?((ll*)p)[i.q[k][1]]:0};return r;}PI_A void p_sc(void*p,int m,const PV&i,const PV&a){Q8 if(m>>k&1)((ll*)p)[i.q[k/2][k%2]]=a.q[k/2][k%2];}
PI_A PV p_p1(const PV&i,PV a){return p_ga(255,i,&a);}PI_A PV p_bl(int m,const PV&a,const PV&b){PV r;Q4 r.q[k]=H_{(m>>2*k&1?b:a).q[k][0],(m>>2*k&2?b:a).q[k][1]};return r;}PI_A int p_ts(const PV&a,const PV&b){H_ z=a.q[0]&b.q[0]|a.q[1]&b.q[1]|a.q[2]&b.q[2]|a.q[3]&b.q[3];return!_mm_testz_si128(z,z);} // only its truth value is used
PI_A PV p_pb(const PV&x){PV a=p_sh8(x,p_bc(_mm_set_epi64x(0x0f070e060d050c04,0x0b030a0209010800)));H_ b=_mm_unpacklo_epi16(a.q[0],a.q[1]),c=_mm_unpackhi_epi16(a.q[0],a.q[1]),d=_mm_unpacklo_epi16(a.q[2],a.q[3]),e=_mm_unpackhi_epi16(a.q[2],a.q[3]);return{_mm_unpacklo_epi32(b,d),_mm_unpackhi_epi32(b,d),_mm_unpacklo_epi32(c,e),_mm_unpackhi_epi32(c,e)};}
PI_A PV p_mx(const PV&s,ll m,const PV&a){PV r;Q4 r.q[k]=s.q[k]^(s.q[k]^a.q[k])&H_{-(m>>2*k&1),-(m>>2*k+1&1)};return r;}
#define _mm512_mask_xor_epi64(s,m,a,b) p_mx(s,m,(a)^(b))
#define I8_ p_set(0,1,2,3,4,5,6,7)
#define __m512i PV
#define _mm512_set1_epi64(a) p_bc(_mm_set1_epi64x(a))
#define _mm512_set1_epi32(a) p_bc(_mm_set1_epi32(a))
#define _mm512_set1_epi8(a) p_bc(_mm_set1_epi8(a))
#define _mm512_setzero_si512() p_bc(_mm_setzero_si128())
#undef _mm512_setr_epi64
#define _mm512_setr_epi64 p_set
#define _mm512_broadcast_i32x4 p_bc
#define _mm512_castsi128_si512 p_bc
#define _mm512_castsi512_si128(a) (a).q[0]
#define _mm512_extracti32x4_epi32(a,i) (a).q[i]
#define _mm512_inserti32x4 p_in
#define _mm512_shuffle_i64x2(a,b,i) p_sx<i>(a,b)
#define _mm512_clmulepi64_epi128(a,b,i) p_cl<i>(a,b)
#define _mm512_ternarylogic_epi64(a,b,c,i) p_t3<i>(a,b,c)
#define _mm512_shldi_epi64(a,b,i) p_shld<i>(a,b)
#define _mm512_shrdi_epi64(a,b,i) p_shrd<i>(a,b)
#define _mm512_bslli_epi128(a,i) p_bsl<i>(a)
#define _mm512_bsrli_epi128(a,i) p_bsr<i>(a)
#define _mm512_ror_epi32(a,i) p_ror<i>(a)
#define _mm512_srai_epi64(a,i) p_sra<i>(a)
#define _mm512_slli_epi64 p_sl
#define _mm512_srli_epi64 p_sr
#define _mm512_slli_epi32 p_sl32
#define _mm512_srli_epi32 p_sr32
#define _mm512_add_epi64(a,b) ((a)+(b))
#define _mm512_xor_si512(a,b) ((a)^(b))
#define _mm512_and_si512(a,b) ((a)&(b))
#define _mm512_add_epi32 p_a32
#define _mm512_mullo_epi64 p_mul
#define _mm512_unpacklo_epi64 p_ul
#define _mm512_unpackhi_epi64 p_uh
#define _mm512_loadu_si512 p_ld
#define _mm512_storeu_si512 p_st
#define _mm512_permutexvar_epi8(i,a) p_pb(a)
#define _mm512_permutexvar_epi64 p_p1
#define _mm512_mask_blend_epi64 p_bl
#define _mm512_mask_blend_epi32(m,a,b) p_b32(a,b)
#define _mm512_test_epi64_mask p_ts
#define _mm512_i64gather_epi64(i,p,s) p_ga(255,i,p)
#define _mm512_mask_i64gather_epi64(z,m,i,p,s) p_ga(m,i,p)
#define _mm512_i64scatter_epi64(p,i,a,s) p_sc(p,255,i,a)
#define _mm512_mask_i64scatter_epi64(p,m,i,a,s) p_sc(p,m,i,a)
#define _mm512_mask_storeu_epi64(p,m,a) p_sc(p,m,I8_,a)
#ifndef __BMI2__
PI_A uint64_t p_pext(uint64_t x,uint64_t m){uint64_t r=0;for(int n=0;m;){uint64_t t=m&~(m+(m&-m));r|=(x&t)>>__builtin_ctzll(m)-n;n+=__builtin_popcountll(t);m^=t;}return r;} // public masks
PI_A uint64_t p_pdep(uint64_t x,uint64_t m){uint64_t r=0;for(;m;m&=m-1,x>>=1)r|=m&-m&-(x&1);return r;}
#define _pdep_u64 p_pdep
#define _pext_u64 p_pext
#define _bzhi_u64(x,n) ((n)>63?(x):(x)&(1ull<<(n))-1)
#endif
#ifdef __AVX2__
typedef __m256i Y;
#define TY _mm256_shuffle_epi8
#define BY _mm256_broadcastsi128_si256
#define YUL _mm256_unpacklo_epi64
#define YUH _mm256_unpackhi_epi64
#else
typedef H_ Y;
#define TY _mm_shuffle_epi8
#define BY(a) (a)
#endif
enum{Z=sizeof(Y)/8};typedef unsigned long long YU __attribute__((vector_size(8*Z),may_alias));typedef ll Yu __attribute__((vector_size(8*Z),may_alias,aligned(1)));
#define NLO(x) ((x)&0x0f0f0f0f0f0f0f0f)
#define NHI(x) (Y)((YU)(x)>>4&0x0f0f0f0f0f0f0f0f)
typedef unsigned YD __attribute__((vector_size(8*Z),may_alias));typedef int YI __attribute__((vector_size(8*Z),may_alias)); // the same operations on one native vector
PI_A Y p_sl(Y a,int i){return(Y)((YU)a<<i);}PI_A Y p_sr(Y a,int i){return(Y)((YU)a>>i);}PI_A Y p_sl32(Y a,int i){return(Y)((YD)a<<i);}PI_A Y p_sr32(Y a,int i){return(Y)((YD)a>>i);}PI_A Y p_a32(Y a,Y b){return(Y)((YD)a+(YD)b);}template<int i>PI_A Y p_shrd(Y a,Y b){return(Y)((YU)a>>i|(YU)b<<64-i);}template<int i>PI_A Y p_sra(Y a){return a<0;}PI_A Y y3(Y a,Y b,Y c){return a^b^c;}
template<int i>PI_A Y p_ror(Y a){return i==16?TY(a,BY(_mm_set_epi64x(0x0d0c0f0e09080b0a,0x0504070601000302))):i==8?TY(a,BY(_mm_set_epi64x(0x0c0f0e0d080b0a09,0x0407060500030201))):(Y)((YD)a>>i|(YD)a<<32-i);}
#ifdef __AVX2__
PI_A Y p_b32(Y a,Y b){return _mm256_blend_epi32(a,b,0xaa);}
#else
PI_A Y p_b32(Y a,Y b){return _mm_blend_epi16(a,b,0xcc);}
#endif
extern "C"{void kp(uint64_t*,int),kq8(PV*),kl8_(const PV*const*,PV*);int kn8_(const PV*,const PV*,uint64_t,int,PV*);} // keccak_lanes.cpp
