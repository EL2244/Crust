# Arithmetic modulo a 255-bit prime

These C++ headers support the prototype of [the lattice-node design](../../systems/lattice-node-design/) and the timings of [the folding step for polynomial oracles](../../recursion/polynomial-oracle-folding/). One prime is the modulus of the circuits and of the lattice commitments:

```math
p = 2^{254} + 45560315531419706090280762371685220353.
```

It is the smaller of the two Pasta primes, over which Tachyon's circuits run; we borrow only the field. Since $p \equiv 1 \pmod{128}$, the ring $`\mathbb{F}_p[X]/(X^{64}+1)`$ splits into 64 copies of $`\mathbb{F}_p`$.

`field.h` implements the field in Montgomery form, and `-DFASTMUL` swaps in the assembly of `field_asm.h`, which needs BMI2 and ADX. `vectors.h` declares the vector routines, which [the design's kernels](../../systems/lattice-node-design/node/kernels.cpp) define. [`kernel_checks.cpp`](../../systems/lattice-node-design/tests/kernel_checks.cpp) compares the field with GMP. The code needs x86-64 and OpenSSL, and is not constant-time.
