# Kernels for AArch64

These files let [the recursive design's provers](../recursive-proof/), and the programs of [the runs on Arm](../../systems/arm-wallet-runs/), run on phones and other AArch64 processors.

- `immintrin.h` writes the 128-bit x86 intrinsics that our provers use in NEON and PMULL. With this folder on the include path, code for SSE4, PCLMULQDQ and BMI2 compiles unchanged, and [the inner proofs](../recursive-proof/inner/) build this way. `-DNEON_CLEAN_INDEX` skips the masking of indices in byte shuffles, for code whose indices need none.
- `make_blake3.py` writes `blake3.s`, which makes sixteen BLAKE3 compressions at once: twelve in the vector unit and four in the integer unit.
- `make_additive_fft.py` writes `additive_fft.s`, the layers of the additive FFT over $\mathrm{GF}(2^{64})$.
- `avx2_on_neon.h` and `avx512_on_neon.h` do the same as `immintrin.h` for the wider intrinsics.
- `gen_keccak4.py` writes `keccak4.h`, four Keccak permutations at once: two in the vector unit and two in the integer unit.
- `test.c` compares the routines of the two `.s` files with plain C; [`assembly_test.py`](../assembly_test.py) runs it under QEMU.

Each routine begins with a landing pad (`bti c`). The `.s` files do not mark their objects as BTI-compatible, since Rust includes them in objects whose compiled code may have no pads. A program that links them as separate objects is therefore not marked either.
