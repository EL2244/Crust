# Ring arithmetic for private lookups

[Private batch lookup](../../../notes/delivery/private-batch-lookup.md) and [abort-safe private information retrieval](../../../notes/delivery/abort-safe-linear-pir.md) each encrypt their queries with a lattice scheme, called the *box*. Both prototypes use `arith.h`, which multiplies polynomials modulo $X^{2048}+1$ and a 53-bit prime by the number-theoretic transform. It also has ChaCha20, high-precision discrete Gaussian samplers, bit packing, an allocator and a parallel loop.

The including file defines the modulus `Q` and the error distribution (`EA`, `EB`, `EL` and `CT`), as in [this example](../../delivery/private-batch-lookup/box/arith.h). The code is written for experiments and needs clang. It uses AVX-512 where the compiler targets it, unless `-DNO512` is set. Its generator `rnd` is for test data only.

`selftest.c` prints a ChaCha20 vector of RFC 8439, compares products with schoolbook products, and measures the variance of both samplers (`selftest.out`). Its first line is the command that runs it.
