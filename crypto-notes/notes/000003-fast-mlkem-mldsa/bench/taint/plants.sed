# Controls: a branch on four secret bytes that all calls take alike, in the samplers of s1 and s2, ML-KEM and the hash functions.
# Each is put on an existing line, so that the places in accept.txt stay.
s/^FASTP_LOCAL fastpq_dsa_eta[24]_avx.*/&; movl (%rsi), %eax; xorl $0xfedcbafe, %eax; cmpl $-1, %eax; jae 9f; nop; 9:/
s/^FASTP_LOCAL fastpq_dsa_eta[24]_neon/&; ldr w9, [x1]; eor w9, w9, #0xfefefefe; cmn w9, #1; b.hs 9f; nop; 9:/
s/^    s\[count\] = .*/& PLANT(bytes)/
s/^  edge_copy(key, w->g, 32);/& PLANT(key)/
s/ L(kem_select)(key, .*/& PLANT(key)/
s/^  size_t at = squeeze_at(.*/& PLANT(out)/
s/PLANT(\([a-z]*\))/{ uint32_t seen; memcpy(\&seen, \1, 4); if (seen == 0x01234501) __asm__ volatile("nop"); }/
