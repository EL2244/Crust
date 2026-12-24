# Code for the diversified KEM

This folder has a prototype of [the diversified KEM](../../../notes/delivery/diversified-kem.md), its tests, and the programs behind its figures. Run `bash gen.sh` first, to write headers and test vectors into `bin/`. The scripts need gcc, g++, clang and Python with mpmath and numpy; the widest build requires an x86 core with AVX-512.

## The scheme

- `scheme.txt` specifies the scheme byte for byte. Its hash enters every oracle, so any edit changes the test vectors. Here and in the code, `sg` is the address word $g$, `cx` the context word $w$, and `ek` the packed vector $\mathbf{b}$.
- `reference.py` implements it with big integers, `kem.c` in C with products modulo four 16-bit primes. The AVX-512, AVX2 and SSE4 builds search the sampler tables through register shuffles with secret indices, assuming those instructions run in fixed time. `-DPLAIN` scans whole tables instead, and `-DLN=1` gives scalar code.
- `device.c` has Addr and Enc for the Cortex-M4, with Keccak from `shared/cortex-emulator/keccak_asm.py`. With `FULL=1` it scans whole tables. With `FULL=0` it reads a table in RAM at secret indices, and assumes that there is no data cache.

Two things matter in a port. Rounding hides most faults of the wide sampler from end-to-end vectors, so a port must also match the lines of the vectors that start with `chi`. They give the outputs of the sampler `Chi` of `scheme.txt` on inputs with many escapes and at the edges of its tables. Second, `kem.c` sets MXCSR to 0x1fbf, since the time of Intel's vector multiplications can depend on it, but leaves the modes for data-independent timing (DOITM, DIT on Arm) to the system.

## Figures

- `failure.sh` sums the bound on the mean failure rate over all signed sets of four coefficients (`failure.c`), in doubles with a margin, and writes `failure.out`.
- `failure_check.py` computes two weaker forms of that bound, one on a coarser grid and one in closed form.
- `tables.py` makes the sampler tables and the constants of the products, and computes the samplers' distances from exact Gaussians (`tables.out`).
- `sizes.cc` runs the product steps of `kem.c` on bounds rather than values, fails if a 16-bit sum could overflow, and counts how many reductions the bounds require (last line of `tables.out`).
- `sampler_bounds.py` evaluates the bound of Lemma 9 on those distances, and on those of the samplers for key-shaped errors (`sampler_bounds.out`).
- `block_size.py` gives the core-SVP block sizes of the two Module-LWE instances.
- `bounds.py` evaluates the statistical terms of Theorems 3, 5(c) and 6, and the constants in the proofs (`bounds.out`).
- `rough_model.py` evaluates the lattice terms on the page's rough model, and the term for keys and seeds hashed from other secrets (`rough_model.out`).
- `timing.sh` gives median and minimum times and counts Keccak permutations (`timing.c`, `timing.out`). It also times the extra work of key-shaped errors, with the wide sampler's tables standing in for that variant's own.
- `device.py` emulates the device code with a cycle model, and `device_samplers.py` then checks its samplers. Both use [the Cortex-M4 emulator](../../shared/cortex-emulator/), and need ld.lld and the LLVM binary tools.

## Tests

`test.sh` compares the C builds with the Python vectors (`vectors.c`), runs round trips, noise statistics, forgeries and products at extreme values (`test.c`), and checks the decoder's radius (`radius.c`). It writes `test.out`. It also builds eleven mutants with one deliberate fault apiece, to show that the tests catch them. The top of `kem.c` lists them. After that it removes the reductions of the products one at a time, each from all levels of its transform together, and the tests must detect each removal. `test_arm.sh` runs the vectors, `test.c` and the eleven mutants on AArch64, or under QEMU (`test_arm.out`).

[The leak tests](../../../bench/ct/README.md) follow the secrets through twelve builds of `kem.c` and time it. They do not cover power analysis or faults. Each call wipes the stack to a fixed depth, which covers the optimized builds of `test.sh` if they are linked with `-Wl,-z,now`; otherwise resolving a symbol during the first call can leave secrets below it. Unoptimized builds go deeper, and registers are not cleared.
