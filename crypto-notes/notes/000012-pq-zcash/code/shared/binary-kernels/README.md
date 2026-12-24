# Binary-field and hash kernels

These headers hold the inner loops of several C and C++ provers, including [the batch Keccak prover](../../../notes/short-proofs/batch-keccak-prover.md). They need Linux and AVX-512 with VBMI, VBMI2, GFNI and VPCLMULQDQ, and are not constant-time.

- `field.h`, which is included first, has $\mathrm{GF}(2^{128})$ and $\mathrm{GF}(256)$, linear maps on 128-bit vectors, the additive FFT in a Cantor basis, Keccak on one state or eight, a timer and an allocator.
- `field8.h` works on eight field elements at once, with their low and high halves in separate vectors.
- `blake3.h` computes one BLAKE3 compression, or 16 at once. The including file defines `u32`.

Programs that include them are compiled with `-fno-strict-aliasing`. `selftest.c` prints known answers for SHA3-256, TurboSHAKE256 and BLAKE3, and compares the vector kernels, the products and the FFT with direct computations (`selftest.out`). Its first line is the command that runs it.
