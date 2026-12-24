# Inversion gates and local challenges: code

This folder contains the prototypes and checks for [Fast provers from inversion gates and local challenges](../../../notes/short-proofs/inversion-gates.md). The differences between the prototypes and the specifications are listed in Section H of that page. Keys, seeds and witnesses are fixed test values.

## Small checks

`python3 reference.py` runs the protocol of section B over toy fields with an ideal commitment, on true and false witnesses. It also checks the rank in Lemma 9, Lemmas 2 and 14 on all inputs, and the moduli of the fields. Last, it computes the error bounds and counts bytes and hash calls.

`python3 circuit.py` tallies how many AND gates each verifier would use inside a circuit.

`python3 deletions.py` deletes one check at a time from the two verifiers below, rebuilds them, and names the tests that notice.

## The gate proof

`gates/` holds the prover, the verifier and their tests. The payment statement comes from [`shared/gate-statement`](../../shared/gate-statement/) and the vector kernels from [`shared/simd`](../../shared/simd/). `sh build.sh` compiles `commitment.c` with gcc and `gates.cpp` with clang, for an x86-64 processor with AVX-512, GFNI, VAES, VPCLMULQDQ and SHA-NI. It builds `gates`, at the parameters of section C, and `gates32`, with seeds of 32 bytes.

| Command | What it does |
|---|---|
| `./gates test 40` | Tests honest proofs, altered proofs, cheating provers, proofs that break one rule each, and the prover's refusals |
| `./gates cheat 1200` | Runs an adaptive cheater against a code of distance 2 |
| `./gates misuse 100` | Proves twice under one key, and tries to recover the witness from the two proofs (`recover.h`) |
| `./gates restarts 100000` | Counts the runs that are not good |
| `./gates time`, `./gates first` | Time the warm prover by stages, and the first proof of a process |
| `python3 groestl.py` | Computes plain Grøstl-256, to compare the permutation with |

`sh run.sh` prints `gates.out`, and `sh run.sh time` prints `times.out`.

## The streamed proof

The proof of two AES-128 blocks lives in `streaming/`. Running `sh build.sh` makes the native program `stream` and two Cortex-M4 images, the one-pass `pass1.elf` and the two-pass `pass2.elf`. The build calls for gcc, clang and ld.lld. `sh run.sh` then writes the three outputs and finishes in a few minutes on several cores.

| Command | What it does |
|---|---|
| `./stream 400` | Tests honest proofs, altered proofs and cheating provers, and counts what single bit flips do in both modes |
| `python3 emulate.py pass1.elf 1 out.bin` | Reports cycles, flash and RAM. With seed 1, `out.bin` equals the `proof.bin` that `./stream` writes |
| `python3 faults.py` | Recovers the secret from the emulated firmware by the misuses and faults of section F, with the host's side in `recover.c` |

The scripts use [the Cortex-M4 emulator](../../shared/cortex-emulator/) and llvm-nm. The cycle counts follow a timing model with zero wait states and can change from one compiler to another. Passing `blocks` as the final argument makes `emulate.py` print a hash of the trace of executed blocks, which is useful when comparing seeds. `gen_asm.py` generates the assembly of the hash and of the linear hashes, and the chain starts from the digest of `spec.txt`.
