// avx2.h: the AVX-512 intrinsics of the proof libraries on pairs of 256-bit registers; GFNI and wide carry-less products are emulated where absent.
#pragma once
#include <immintrin.h>
typedef __m512i w2V_; typedef __m256i w2H_; typedef __v8du w2U_;
#define w2I_ static inline __attribute__((always_inline))
w2I_ w2H_ w2LO(w2V_ a){return __builtin_shufflevector(a,a,0,1,2,3);} w2I_ w2H_ w2HI(w2V_ a){return __builtin_shufflevector(a,a,4,5,6,7);} w2I_ w2V_ w2CT(w2H_ a,w2H_ b){return __builtin_shufflevector(a,b,0,1,2,3,4,5,6,7);} w2I_ w2V_ w2DU(w2H_ a){return w2CT(a,a);}
w2I_ w2V_ w2s64_(long a,long b,long c,long d,long e,long f,long g,long h){return (w2V_){a,b,c,d,e,f,g,h};} w2I_ w2V_ w2s32_(int a,int b,int c,int d,int e,int f,int g,int h,int i,int j,int k,int l,int m,int n,int o,int p){return (w2V_)(__v16si){a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p};}
#define w2PA_(k,m) __builtin_parity((k)&(m))
#define w2TL(T,a,b,c,k) ({T w2x_=(T)(a),w2y_=(T)(b),w2z_=(T)(c),w2r_={0}; if(w2PA_(k,1))w2r_=~w2r_; if(w2PA_(k,3))w2r_^=w2z_; if(w2PA_(k,5))w2r_^=w2y_; if(w2PA_(k,15))w2r_^=w2y_&w2z_; if(w2PA_(k,17))w2r_^=w2x_; if(w2PA_(k,51))w2r_^=w2x_&w2z_; if(w2PA_(k,85))w2r_^=w2x_&w2y_; if(w2PA_(k,255))w2r_^=w2x_&w2y_&w2z_; w2r_;})
w2I_ w2H_ w2b8_(unsigned m){w2H_ t=_mm256_set1_epi64x(0x8040201008040201); return _mm256_cmpeq_epi8(_mm256_shuffle_epi8(_mm256_set1_epi32(m),_mm256_setr_epi64x(0,0x0101010101010101,0x0202020202020202,0x0303030303030303))&t,t);} w2I_ w2V_ w2m8_(unsigned long long m){return w2CT(w2b8_(m),w2b8_(m>>32));}
w2I_ w2H_ w2b16_(unsigned m){w2H_ t=_mm256_setr_epi16(1,2,4,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,-32768); return _mm256_cmpeq_epi16(_mm256_set1_epi16(m)&t,t);} w2I_ w2V_ w2m16_(unsigned m){return w2CT(w2b16_(m),w2b16_(m>>16));}
w2I_ w2H_ w2b32_(unsigned m){w2H_ t=_mm256_setr_epi32(1,2,4,8,16,32,64,128); return _mm256_cmpeq_epi32(_mm256_set1_epi32(m)&t,t);} w2I_ w2V_ w2m32_(unsigned m){return w2CT(w2b32_(m),w2b32_(m>>8));}
w2I_ w2H_ w2b64_(unsigned m){w2H_ t={1,2,4,8}; return _mm256_cmpeq_epi64(_mm256_set1_epi64x(m)&t,t);} w2I_ w2V_ w2m64_(unsigned m){return w2CT(w2b64_(m),w2b64_(m>>4));}
w2I_ w2V_ w2bl_(w2V_ m,w2V_ a,w2V_ b){return w2CT(_mm256_blendv_epi8(w2LO(a),w2LO(b),w2LO(m)),_mm256_blendv_epi8(w2HI(a),w2HI(b),w2HI(m)));}
w2I_ unsigned long long w2e8_(w2V_ a,w2V_ b){return (unsigned)_mm256_movemask_epi8(_mm256_cmpeq_epi8(w2LO(a),w2LO(b)))|(unsigned long long)(unsigned)_mm256_movemask_epi8(_mm256_cmpeq_epi8(w2HI(a),w2HI(b)))<<32;}
w2I_ __mmask8 w2z64_(w2V_ a){w2H_ z={0}; return _mm256_movemask_pd((__m256d)_mm256_cmpeq_epi64(w2LO(a),z))|_mm256_movemask_pd((__m256d)_mm256_cmpeq_epi64(w2HI(a),z))<<4;}
w2I_ w2H_ w2t8_(w2H_ i,w2H_ a){w2H_ j=i&_mm256_set1_epi8(15); return _mm256_blendv_epi8(_mm256_shuffle_epi8(_mm256_permute2x128_si256(a,a,0),j),_mm256_shuffle_epi8(_mm256_permute2x128_si256(a,a,17),j),_mm256_slli_epi16(i,3));}
w2I_ w2H_ w2u8_(w2H_ i,w2V_ a){return _mm256_blendv_epi8(w2t8_(i,w2LO(a)),w2t8_(i,w2HI(a)),_mm256_slli_epi16(i,2));} w2I_ w2V_ w2p8_(w2V_ i,w2V_ a){return w2CT(w2u8_(w2LO(i),a),w2u8_(w2HI(i),a));} w2I_ w2V_ w2q8_(w2V_ a,w2V_ i,w2V_ b){return w2bl_((w2V_)((w2U_)i<<1),w2p8_(i,a),w2p8_(i,b));}
w2I_ w2H_ w2u32_(w2H_ i,w2V_ a){return (w2H_)_mm256_blendv_ps((__m256)_mm256_permutevar8x32_epi32(w2LO(a),i),(__m256)_mm256_permutevar8x32_epi32(w2HI(a),i),(__m256)_mm256_slli_epi32(i,28));} w2I_ w2V_ w2p32_(w2V_ i,w2V_ a){return w2CT(w2u32_(w2LO(i),a),w2u32_(w2HI(i),a));}
w2I_ w2V_ w2q32_(w2V_ a,w2V_ i,w2V_ b){return w2bl_((w2V_)((__v16si)i<<27>>31),w2p32_(i,a),w2p32_(i,b));} w2I_ w2V_ w2i64_(w2V_ i){w2U_ j=((w2U_)i&15)*2; return (w2V_)(j|(j+1)<<32);}
#ifdef __VPCLMULQDQ__
#define w2CL2 _mm256_clmulepi64_epi128
#else
#define w2CL2(a,b,k) _mm256_set_m128i(_mm_clmulepi64_si128(_mm256_extracti128_si256(a,1),_mm256_extracti128_si256(b,1),k),_mm_clmulepi64_si128(_mm256_castsi256_si128(a),_mm256_castsi256_si128(b),k))
#define __VPCLMULQDQ__ 1
#endif
#ifndef __GFNI__
w2I_ w2H_ w2gm_(w2H_ a,w2H_ b){w2H_ z={0},r=z,t[8]; _Pragma("unroll") for(int i=0;i<8;i++)t[i]=a,a=_mm256_add_epi8(a,a)^(_mm256_cmpgt_epi8(z,a)&_mm256_set1_epi8(27)); _Pragma("unroll") for(int i=7;i>=0;i--)r^=t[i]&_mm256_cmpgt_epi8(z,b),b=_mm256_add_epi8(b,b); return r;}
w2I_ __v4du w2sw_(__v4du word,unsigned long long mask,int s){__v4du d=(word>>s^word)&mask; return word^d^d<<s;} w2I_ w2H_ w2ga_(w2H_ x,w2H_ A,int c){__v4du a=(__v4du)_mm256_shuffle_epi8(A,_mm256_setr_epi64x(0x0001020304050607,0x08090a0b0c0d0e0f,0x0001020304050607,0x08090a0b0c0d0e0f)); a=w2sw_(w2sw_(w2sw_(a,0x00aa00aa00aa00aa,7),0x0000cccc0000cccc,14),0xf0f0f0f0,28); w2H_ z={0},r=_mm256_set1_epi8(c); _Pragma("unroll") for(int i=7;i>=0;i--)r^=_mm256_shuffle_epi8((w2H_)a,_mm256_setr_epi64x(0x0101010101010101*i,0x0101010101010101*(8+i),0x0101010101010101*i,0x0101010101010101*(8+i)))&_mm256_cmpgt_epi8(z,x),x=_mm256_add_epi8(x,x); return r;}
#undef _mm256_gf2p8affine_epi64_epi8
#define _mm256_gf2p8affine_epi64_epi8 w2ga_
#define _mm256_gf2p8mul_epi8 w2gm_
#define _mm_gf2p8mul_epi8(a,b) _mm256_castsi256_si128(w2gm_(_mm256_castsi128_si256(a),_mm256_castsi128_si256(b)))
#define __GFNI__ 1
#endif
#define __AVX512F__ 1
#define __AVX512VBMI__ 1
#define asm(...)
#undef _mm512_shuffle_epi8
#define _mm512_shuffle_epi8(a,b) ({w2V_ w2a_=(w2V_)(a),w2b_=(w2V_)(b); w2CT(_mm256_shuffle_epi8(w2LO(w2a_),w2LO(w2b_)),_mm256_shuffle_epi8(w2HI(w2a_),w2HI(w2b_)));})
#undef _mm512_add_epi8
#define _mm512_add_epi8(a,b) ({w2V_ w2a_=(w2V_)(a),w2b_=(w2V_)(b); w2CT(_mm256_add_epi8(w2LO(w2a_),w2LO(w2b_)),_mm256_add_epi8(w2HI(w2a_),w2HI(w2b_)));})
#undef _mm512_add_epi32
#define _mm512_add_epi32(a,b) ({w2V_ w2a_=(w2V_)(a),w2b_=(w2V_)(b); w2CT(_mm256_add_epi32(w2LO(w2a_),w2LO(w2b_)),_mm256_add_epi32(w2HI(w2a_),w2HI(w2b_)));})
#undef _mm512_add_epi64
#define _mm512_add_epi64(a,b) ({w2V_ w2a_=(w2V_)(a),w2b_=(w2V_)(b); w2CT(_mm256_add_epi64(w2LO(w2a_),w2LO(w2b_)),_mm256_add_epi64(w2HI(w2a_),w2HI(w2b_)));})
#undef _mm512_unpacklo_epi8
#define _mm512_unpacklo_epi8(a,b) ({w2V_ w2a_=(w2V_)(a),w2b_=(w2V_)(b); w2CT(_mm256_unpacklo_epi8(w2LO(w2a_),w2LO(w2b_)),_mm256_unpacklo_epi8(w2HI(w2a_),w2HI(w2b_)));})
#undef _mm512_unpackhi_epi8
#define _mm512_unpackhi_epi8(a,b) ({w2V_ w2a_=(w2V_)(a),w2b_=(w2V_)(b); w2CT(_mm256_unpackhi_epi8(w2LO(w2a_),w2LO(w2b_)),_mm256_unpackhi_epi8(w2HI(w2a_),w2HI(w2b_)));})
#undef _mm512_unpacklo_epi32
#define _mm512_unpacklo_epi32(a,b) ({w2V_ w2a_=(w2V_)(a),w2b_=(w2V_)(b); w2CT(_mm256_unpacklo_epi32(w2LO(w2a_),w2LO(w2b_)),_mm256_unpacklo_epi32(w2HI(w2a_),w2HI(w2b_)));})
#undef _mm512_unpackhi_epi32
#define _mm512_unpackhi_epi32(a,b) ({w2V_ w2a_=(w2V_)(a),w2b_=(w2V_)(b); w2CT(_mm256_unpackhi_epi32(w2LO(w2a_),w2LO(w2b_)),_mm256_unpackhi_epi32(w2HI(w2a_),w2HI(w2b_)));})
#undef _mm512_unpacklo_epi64
#define _mm512_unpacklo_epi64(a,b) ({w2V_ w2a_=(w2V_)(a),w2b_=(w2V_)(b); w2CT(_mm256_unpacklo_epi64(w2LO(w2a_),w2LO(w2b_)),_mm256_unpacklo_epi64(w2HI(w2a_),w2HI(w2b_)));})
#undef _mm512_unpackhi_epi64
#define _mm512_unpackhi_epi64(a,b) ({w2V_ w2a_=(w2V_)(a),w2b_=(w2V_)(b); w2CT(_mm256_unpackhi_epi64(w2LO(w2a_),w2LO(w2b_)),_mm256_unpackhi_epi64(w2HI(w2a_),w2HI(w2b_)));})
#undef _mm512_gf2p8mul_epi8
#define _mm512_gf2p8mul_epi8(a,b) ({w2V_ w2a_=(w2V_)(a),w2b_=(w2V_)(b); w2CT(_mm256_gf2p8mul_epi8(w2LO(w2a_),w2LO(w2b_)),_mm256_gf2p8mul_epi8(w2HI(w2a_),w2HI(w2b_)));})
#undef _mm512_and_si512
#define _mm512_and_si512(a,b) ({w2V_ w2a_=(w2V_)(a),w2b_=(w2V_)(b); w2CT(_mm256_and_si256(w2LO(w2a_),w2LO(w2b_)),_mm256_and_si256(w2HI(w2a_),w2HI(w2b_)));})
#undef _mm512_or_si512
#define _mm512_or_si512(a,b) ({w2V_ w2a_=(w2V_)(a),w2b_=(w2V_)(b); w2CT(_mm256_or_si256(w2LO(w2a_),w2LO(w2b_)),_mm256_or_si256(w2HI(w2a_),w2HI(w2b_)));})
#undef _mm512_xor_si512
#define _mm512_xor_si512(a,b) ({w2V_ w2a_=(w2V_)(a),w2b_=(w2V_)(b); w2CT(_mm256_xor_si256(w2LO(w2a_),w2LO(w2b_)),_mm256_xor_si256(w2HI(w2a_),w2HI(w2b_)));})
#undef _mm512_andnot_si512
#define _mm512_andnot_si512(a,b) ({w2V_ w2a_=(w2V_)(a),w2b_=(w2V_)(b); w2CT(_mm256_andnot_si256(w2LO(w2a_),w2LO(w2b_)),_mm256_andnot_si256(w2HI(w2a_),w2HI(w2b_)));})
#undef _mm512_srli_epi64
#define _mm512_srli_epi64(a,k) ({w2V_ w2a_=(w2V_)(a); w2CT(_mm256_srli_epi64(w2LO(w2a_),k),_mm256_srli_epi64(w2HI(w2a_),k));})
#undef _mm512_slli_epi64
#define _mm512_slli_epi64(a,k) ({w2V_ w2a_=(w2V_)(a); w2CT(_mm256_slli_epi64(w2LO(w2a_),k),_mm256_slli_epi64(w2HI(w2a_),k));})
#undef _mm512_srli_epi32
#define _mm512_srli_epi32(a,k) ({w2V_ w2a_=(w2V_)(a); w2CT(_mm256_srli_epi32(w2LO(w2a_),k),_mm256_srli_epi32(w2HI(w2a_),k));})
#undef _mm512_slli_epi32
#define _mm512_slli_epi32(a,k) ({w2V_ w2a_=(w2V_)(a); w2CT(_mm256_slli_epi32(w2LO(w2a_),k),_mm256_slli_epi32(w2HI(w2a_),k));})
#undef _mm512_srli_epi16
#define _mm512_srli_epi16(a,k) ({w2V_ w2a_=(w2V_)(a); w2CT(_mm256_srli_epi16(w2LO(w2a_),k),_mm256_srli_epi16(w2HI(w2a_),k));})
#undef _mm512_slli_epi16
#define _mm512_slli_epi16(a,k) ({w2V_ w2a_=(w2V_)(a); w2CT(_mm256_slli_epi16(w2LO(w2a_),k),_mm256_slli_epi16(w2HI(w2a_),k));})
#undef _mm512_bsrli_epi128
#define _mm512_bsrli_epi128(a,k) ({w2V_ w2a_=(w2V_)(a); w2CT(_mm256_bsrli_epi128(w2LO(w2a_),k),_mm256_bsrli_epi128(w2HI(w2a_),k));})
#undef _mm512_bslli_epi128
#define _mm512_bslli_epi128(a,k) ({w2V_ w2a_=(w2V_)(a); w2CT(_mm256_bslli_epi128(w2LO(w2a_),k),_mm256_bslli_epi128(w2HI(w2a_),k));})
#undef _mm512_shuffle_epi32
#define _mm512_shuffle_epi32(a,k) ({w2V_ w2a_=(w2V_)(a); w2CT(_mm256_shuffle_epi32(w2LO(w2a_),k),_mm256_shuffle_epi32(w2HI(w2a_),k));})
#undef _mm512_clmulepi64_epi128
#define _mm512_clmulepi64_epi128(a,b,k) ({w2V_ w2a_=(w2V_)(a),w2b_=(w2V_)(b); w2CT(w2CL2(w2LO(w2a_),w2LO(w2b_),k),w2CL2(w2HI(w2a_),w2HI(w2b_),k));})
#undef _mm512_gf2p8affine_epi64_epi8
#define _mm512_gf2p8affine_epi64_epi8(a,b,k) ({w2V_ w2a_=(w2V_)(a),w2b_=(w2V_)(b); w2CT(_mm256_gf2p8affine_epi64_epi8(w2LO(w2a_),w2LO(w2b_),k),_mm256_gf2p8affine_epi64_epi8(w2HI(w2a_),w2HI(w2b_),k));})
#undef _mm512_shuffle_ps
#define _mm512_shuffle_ps(a,b,k) ({w2V_ w2a_=(w2V_)(a),w2b_=(w2V_)(b); (__m512)w2CT((w2H_)_mm256_shuffle_ps((__m256)w2LO(w2a_),(__m256)w2LO(w2b_),k),(w2H_)_mm256_shuffle_ps((__m256)w2HI(w2a_),(__m256)w2HI(w2b_),k));})
#undef _mm512_shuffle_i64x2
#define _mm512_shuffle_i64x2(a,b,k) __builtin_shufflevector((w2V_)(a),(w2V_)(b),2*((k)&3),2*((k)&3)+1,2*((k)>>2&3),2*((k)>>2&3)+1,8+2*((k)>>4&3),9+2*((k)>>4&3),8+2*((k)>>6&3),9+2*((k)>>6&3))
#undef _mm512_shuffle_i32x4
#define _mm512_shuffle_i32x4(a,b,k) __builtin_shufflevector((w2V_)(a),(w2V_)(b),2*((k)&3),2*((k)&3)+1,2*((k)>>2&3),2*((k)>>2&3)+1,8+2*((k)>>4&3),9+2*((k)>>4&3),8+2*((k)>>6&3),9+2*((k)>>6&3))
#undef _mm512_set1_epi64
#define _mm512_set1_epi64(x) w2DU(_mm256_set1_epi64x(x))
#undef _mm512_set1_epi8
#define _mm512_set1_epi8(x) w2DU(_mm256_set1_epi8(x))
#undef _mm512_set1_epi32
#define _mm512_set1_epi32(x) w2DU(_mm256_set1_epi32(x))
#undef _mm512_setzero_si512
#define _mm512_setzero_si512() ((w2V_){0})
#undef _mm512_broadcast_i32x4
#define _mm512_broadcast_i32x4(x) w2DU(_mm256_broadcastsi128_si256(x))
#undef _mm512_broadcast_i64x2
#define _mm512_broadcast_i64x2(x) w2DU(_mm256_broadcastsi128_si256(x))
#undef _mm512_broadcastb_epi8
#define _mm512_broadcastb_epi8(x) w2DU(_mm256_broadcastb_epi8(x))
#undef _mm512_set4_epi32
#define _mm512_set4_epi32(a,b,c,e) w2DU(_mm256_broadcastsi128_si256(_mm_set_epi32(a,b,c,e)))
#undef _mm512_setr_epi64
#define _mm512_setr_epi64(...) w2s64_(__VA_ARGS__)
#undef _mm512_set_epi64
#define _mm512_set_epi64(a,b,c,e,f,g,h,i) w2s64_(i,h,g,f,e,c,b,a)
#undef _mm512_setr_epi32
#define _mm512_setr_epi32(...) w2s32_(__VA_ARGS__)
#undef _mm512_loadu_si512
#define _mm512_loadu_si512(p) ((w2V_)*(const __m512i_u*)(p))
#undef _mm512_load_si512
#define _mm512_load_si512(p) ((w2V_)*(const __m512i_u*)(p))
#undef _mm512_storeu_si512
#define _mm512_storeu_si512(p,x) (void)(*(__m512i_u*)(p)=(x))
#undef _mm512_stream_si512
#define _mm512_stream_si512(p,x) ({w2V_ w2a_=(x); w2H_*w2p_=(w2H_*)(p); _mm256_stream_si256(w2p_,w2LO(w2a_)); _mm256_stream_si256(w2p_+1,w2HI(w2a_));})
#undef _mm512_ternarylogic_epi64
#define _mm512_ternarylogic_epi64(a,b,c,k) w2TL(w2V_,a,b,c,k)
#undef _mm512_ternarylogic_epi32
#define _mm512_ternarylogic_epi32(a,b,c,k) w2TL(w2V_,a,b,c,k)
#undef _mm256_ternarylogic_epi64
#define _mm256_ternarylogic_epi64(a,b,c,k) w2TL(w2H_,a,b,c,k)
#undef _mm_ternarylogic_epi64
#define _mm_ternarylogic_epi64(a,b,c,k) w2TL(__m128i,a,b,c,k)
#undef _mm512_rol_epi64
#define _mm512_rol_epi64(a,k) ({w2U_ w2a_=(w2U_)(a); (w2V_)(w2a_<<(k)|w2a_>>(-(k)&63));})
#undef _mm512_ror_epi64
#define _mm512_ror_epi64(a,k) ({w2U_ w2a_=(w2U_)(a); (w2V_)(w2a_>>(k)|w2a_<<(-(k)&63));})
#undef _mm512_rolv_epi64
#define _mm512_rolv_epi64(a,k) ({w2U_ w2a_=(w2U_)(a),w2k_=(w2U_)(k); (w2V_)(w2a_<<(w2k_&63)|w2a_>>(-w2k_&63));})
#undef _mm_rol_epi64
#define _mm_rol_epi64(a,k) ({__v2du w2a_=(__v2du)(a); (__m128i)(w2a_<<(k)|w2a_>>(-(k)&63));})
#undef _mm512_srai_epi64
#define _mm512_srai_epi64(a,k) ((w2V_)(a)>>(k))
#undef _mm512_shldi_epi16
#define _mm512_shldi_epi16(a,b,k) (_mm512_slli_epi16(a,k)|_mm512_srli_epi16(b,16-(k)))
#undef _mm512_shldi_epi32
#define _mm512_shldi_epi32(a,b,k) (_mm512_slli_epi32(a,k)|_mm512_srli_epi32(b,32-(k)))
#undef _mm512_shldi_epi64
#define _mm512_shldi_epi64(a,b,k) (_mm512_slli_epi64(a,k)|_mm512_srli_epi64(b,64-(k)))
#undef _mm512_castsi512_si256
#define _mm512_castsi512_si256(a) w2LO((w2V_)(a))
#undef _mm512_castsi512_si128
#define _mm512_castsi512_si128(a) _mm256_castsi256_si128(w2LO((w2V_)(a)))
#undef _mm512_castsi128_si512
#define _mm512_castsi128_si512(a) w2CT(_mm256_zextsi128_si256(a),(w2H_){0})
#undef _mm512_zextsi128_si512
#define _mm512_zextsi128_si512(a) w2CT(_mm256_zextsi128_si256(a),(w2H_){0})
#undef _mm512_extracti64x4_epi64
#define _mm512_extracti64x4_epi64(a,k) ((k)?w2HI((w2V_)(a)):w2LO((w2V_)(a)))
#undef _mm512_extracti64x2_epi64
#define _mm512_extracti64x2_epi64(a,k) ({w2V_ w2a_=(a); (__m128i)__builtin_shufflevector(w2a_,w2a_,2*(k),2*(k)+1);})
#undef _mm512_inserti64x4
#define _mm512_inserti64x4(a,b,k) ((k)?w2CT(w2LO(a),b):w2CT(b,w2HI(a)))
#undef _mm512_cvtepu8_epi16
#define _mm512_cvtepu8_epi16(a) ((w2V_)__builtin_convertvector((__v32qu)(a),__v32hu))
#undef _mm512_cvtepu16_epi64
#define _mm512_cvtepu16_epi64(a) ((w2V_)__builtin_convertvector((__v8hu)(a),w2U_))
#undef _mm512_cvtepu32_epi64
#define _mm512_cvtepu32_epi64(a) ((w2V_)__builtin_convertvector((__v8su)(a),w2U_))
#undef _mm512_cvtepu8_epi64
#define _mm512_cvtepu8_epi64(a) ({__m128i w2a_=(a); w2CT(_mm256_cvtepu8_epi64(w2a_),_mm256_cvtepu8_epi64(_mm_srli_si128(w2a_,4)));})
#undef _mm512_movm_epi8
#define _mm512_movm_epi8(m) w2m8_(m)
#undef _mm512_permutexvar_epi8
#define _mm512_permutexvar_epi8(i,a) w2p8_(i,a)
#undef _mm512_permutex2var_epi8
#define _mm512_permutex2var_epi8(a,i,b) w2q8_(a,i,b)
#undef _mm512_permutex2var_epi32
#define _mm512_permutex2var_epi32(a,i,b) w2q32_(a,i,b)
#undef _mm512_permutex2var_epi64
#define _mm512_permutex2var_epi64(a,i,b) w2q32_(a,w2i64_(i),b)
#undef _mm512_mask_blend_epi8
#define _mm512_mask_blend_epi8(m,a,b) w2bl_(w2m8_(m),a,b)
#undef _mm512_mask_mov_epi8
#define _mm512_mask_mov_epi8(a,m,b) w2bl_(w2m8_(m),a,b)
#undef _mm512_maskz_mov_epi8
#define _mm512_maskz_mov_epi8(m,b) (w2m8_(m)&(w2V_)(b))
#undef _mm512_mask_blend_epi16
#define _mm512_mask_blend_epi16(m,a,b) w2bl_(w2m16_(m),a,b)
#undef _mm512_mask_mov_epi16
#define _mm512_mask_mov_epi16(a,m,b) w2bl_(w2m16_(m),a,b)
#undef _mm512_maskz_mov_epi16
#define _mm512_maskz_mov_epi16(m,b) (w2m16_(m)&(w2V_)(b))
#undef _mm512_mask_blend_epi32
#define _mm512_mask_blend_epi32(m,a,b) w2bl_(w2m32_(m),a,b)
#undef _mm512_mask_mov_epi32
#define _mm512_mask_mov_epi32(a,m,b) w2bl_(w2m32_(m),a,b)
#undef _mm512_maskz_mov_epi32
#define _mm512_maskz_mov_epi32(m,b) (w2m32_(m)&(w2V_)(b))
#undef _mm512_mask_blend_epi64
#define _mm512_mask_blend_epi64(m,a,b) w2bl_(w2m64_(m),a,b)
#undef _mm512_mask_mov_epi64
#define _mm512_mask_mov_epi64(a,m,b) w2bl_(w2m64_(m),a,b)
#undef _mm512_maskz_mov_epi64
#define _mm512_maskz_mov_epi64(m,b) (w2m64_(m)&(w2V_)(b))
#undef _mm512_maskz_set1_epi8
#define _mm512_maskz_set1_epi8(m,x) (w2m8_(m)&_mm512_set1_epi8(x))
#undef _mm512_maskz_set1_epi64
#define _mm512_maskz_set1_epi64(m,x) (w2m64_(m)&_mm512_set1_epi64(x))
#undef _mm512_mask_xor_epi64
#define _mm512_mask_xor_epi64(s,m,a,b) w2bl_(w2m64_(m),s,(w2V_)(a)^(w2V_)(b))
#undef _mm512_mask_or_epi64
#define _mm512_mask_or_epi64(s,m,a,b) w2bl_(w2m64_(m),s,(w2V_)(a)|(w2V_)(b))
#undef _mm512_maskz_xor_epi64
#define _mm512_maskz_xor_epi64(m,a,b) (w2m64_(m)&((w2V_)(a)^(w2V_)(b)))
#undef _mm512_maskz_permutexvar_epi8
#define _mm512_maskz_permutexvar_epi8(m,i,a) (w2m8_(m)&w2p8_(i,a))
#undef _mm512_mask_permutexvar_epi8
#define _mm512_mask_permutexvar_epi8(s,m,i,a) w2bl_(w2m8_(m),s,w2p8_(i,a))
#undef _mm512_maskz_permutex2var_epi8
#define _mm512_maskz_permutex2var_epi8(m,a,i,b) (w2m8_(m)&w2q8_(a,i,b))
#undef _mm512_maskz_permutexvar_epi64
#define _mm512_maskz_permutexvar_epi64(m,i,a) (w2m64_(m)&w2p32_(w2i64_(i),a))
#undef _mm512_maskz_shuffle_epi8
#define _mm512_maskz_shuffle_epi8(m,a,b) (w2m8_(m)&_mm512_shuffle_epi8(a,b))
#undef _mm512_mask_add_epi8
#define _mm512_mask_add_epi8(s,m,a,b) w2bl_(w2m8_(m),s,_mm512_add_epi8(a,b))
#undef _mm512_mask_shuffle_epi32
#define _mm512_mask_shuffle_epi32(s,m,a,k) w2bl_(w2m32_(m),s,_mm512_shuffle_epi32(a,k))
#undef _mm512_mask_permutex_epi64
#define _mm512_mask_permutex_epi64(s,m,a,k) ({w2V_ w2c_=(a); w2bl_(w2m64_(m),s,w2CT(_mm256_permute4x64_epi64(w2LO(w2c_),k),_mm256_permute4x64_epi64(w2HI(w2c_),k)));})
#undef _mm512_test_epi8_mask
#define _mm512_test_epi8_mask(a,b) (~w2e8_((w2V_)(a)&(w2V_)(b),(w2V_){0}))
#undef _mm512_cmpeq_epi8_mask
#define _mm512_cmpeq_epi8_mask(a,b) w2e8_(a,b)
#undef _mm512_testn_epi64_mask
#define _mm512_testn_epi64_mask(a,b) w2z64_((w2V_)(a)&(w2V_)(b))
#undef _mm512_test_epi64_mask
#define _mm512_test_epi64_mask(a,b) ((__mmask8)~w2z64_((w2V_)(a)&(w2V_)(b)))
#undef _mm512_movepi16_mask
#define _mm512_movepi16_mask(a) ({w2V_ w2a_=(a); (__mmask32)_mm256_movemask_epi8(_mm256_permute4x64_epi64(_mm256_packs_epi16(w2LO(w2a_),w2HI(w2a_)),0xd8));})
#undef _mm512_i64gather_epi64
#define _mm512_i64gather_epi64(i,p,s) ({w2V_ w2a_=(i); w2CT(_mm256_i64gather_epi64((const long long*)(p),w2LO(w2a_),s),_mm256_i64gather_epi64((const long long*)(p),w2HI(w2a_),s));})
#undef _mm512_i32gather_epi32
#define _mm512_i32gather_epi32(i,p,s) ({w2V_ w2a_=(i); w2CT(_mm256_i32gather_epi32((const int*)(p),w2LO(w2a_),s),_mm256_i32gather_epi32((const int*)(p),w2HI(w2a_),s));})
#undef _mm512_i64scatter_epi64
#define _mm512_i64scatter_epi64(p,i,x,s) ({w2V_ w2a_=(i),w2b_=(x); for(int w2j_=0;w2j_<8;w2j_++)*(long long*)((char*)(p)+w2a_[w2j_]*(s))=w2b_[w2j_];})
#undef _mm512_mask_store_epi64
#define _mm512_mask_store_epi64(p,m,x) ({w2V_ w2a_=(x),w2b_=w2m64_(m); long long*w2p_=(long long*)(p); _mm256_maskstore_epi64(w2p_,w2LO(w2b_),w2LO(w2a_)); _mm256_maskstore_epi64(w2p_+4,w2HI(w2b_),w2HI(w2a_));})
#undef _mm512_maskz_loadu_epi64
#define _mm512_maskz_loadu_epi64(m,p) ({w2V_ w2b_=w2m64_(m); const long long*w2p_=(const long long*)(p); w2CT(_mm256_maskload_epi64(w2p_,w2LO(w2b_)),_mm256_maskload_epi64(w2p_+4,w2HI(w2b_)));})
#undef _mm512_maskz_loadu_epi8
#define _mm512_maskz_loadu_epi8(m,p) ({__v64qi w2r_={0}; unsigned long long w2m_=(m); for(int w2j_=0;w2j_<64;w2j_++)if(w2m_>>w2j_&1)w2r_[w2j_]=((const char*)(p))[w2j_]; (w2V_)w2r_;})
#define _mm512_set1_epi16(x) w2DU(_mm256_set1_epi16(x))
