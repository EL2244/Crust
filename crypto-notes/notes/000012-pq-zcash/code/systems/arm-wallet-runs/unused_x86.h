// Intrinsics that headers of shared/proof-node name in functions which the verifier never calls. The linker drops those functions.
__m512i _mm512_shuffle_epi8(), _mm512_srli_epi32(), _mm512_ternarylogic_epi32(), _mm512_rol_epi64(), _mm512_rolv_epi64(), _mm512_set4_epi32();
__m128i _mm_sha256msg1_epu32(), _mm_sha256msg2_epu32(), _mm_sha256rnds2_epu32();
