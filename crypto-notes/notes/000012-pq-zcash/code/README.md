# Code

These programs go with [note 000012](../README.md). Some compute the sizes and security bounds that its pages quote, some try an argument on small cases, and some are working prototypes. Many use test keys and fixed seeds to make their output comparable. Unless they say so, they neither run in constant time nor clear secrets from memory, and many of the lattice prototypes handle secrets in floating point, whose timing and rounding can vary with the operands and the processor. [The leak tests](../bench/ct/README.md) cover the prototypes of trial decryption that are written to run in constant time.

## Checking a figure

The folders mirror the pages. For example, the page [`notes/commitments/lattice-value-commitment.md`](../notes/commitments/lattice-value-commitment.md) says that our lattice commitment takes 594 bytes. The script that computes this is in the folder of the same name, and needs only Python:

    cd commitments/lattice-value-commitment
    python3 params.py

It runs for a few seconds, and the 594 bytes are on the second line. You can also read the result without running anything, in [`params.out`](commitments/lattice-value-commitment/params.out).

Other folders work the same way, except that a few have names of their own and name their page in their first lines. Each has a README that says what its programs compute and how to run them. A `.out` file is the saved output of the program of the same name, or of a run that the README describes. Libraries that several pages use are in [`shared/`](shared/), and programs find them by relative path.

## Prototypes to start with

Ledgers (see [the designs](../conventions.md#the-designs)):

| Prototype | What it is | Main language |
|-|-|-|
| [The recursive design](shared/recursive-proof/) | A proof system that verifies its own proofs, its sixteen circuits and a test ledger, with hash-based proofs that anyone can merge | Rust |
| [The logged design](systems/logged-design/) | A test chain that keeps a public log of its merges, with proofs for approvals (a user's consent to a payment, which the signing device proves in place of a signature), payments, merges and blocks | Python, C++ |
| [The lattice-node design](systems/lattice-node-design/) | A test ledger, wallet and signing device, with proofs merged by lattice folding | C++ |
| [The hash-node](systems/hash-node-design/prototype/) and [prime](systems/prime-measured-costs/) designs | Two ledgers on hash-based recursion: the first keeps Tachyon's tree of proofs, and the second more of Tachyon's own structure | Rust |
| [The tower design](systems/tower-specification/) | A fixed stack of four levels of proof: rules, wallets, devices and a validator, with [wallet and batch proofs](shared/wallet-proof/) and [a block proof](short-proofs/short-tower-block/) | Rust, C |
| [The flat design](systems/flat-ledger-theorems/) | A ledger with no recursion: wallet proofs, [a block prover](shared/keccak-block-proof/) for 1,024 of them, and a test chain | C++, Python |
| [The cell design](shared/cell-prototype/) | A ledger that builds each transaction from identical small pieces, with hash-based proofs that merge | Rust |
| [The sealed-cell and standard-parts designs](shared/sealed-cells/) | Ledgers that prove value and spend authority separately, on a hash-based signature or on ML-DSA-87, with recursive and one-layer block proofs | Rust, C |
| [The registry](systems/registry-specification/) and [one-proof](systems/one-proof-design/) designs | A ledger with a fixed table of circuits, and one with a single proof per payment | Rust, C |
| [The recursive design with exchanged parts](systems/recursive-design-exchanged-parts/) | The recursive design with SLH-DSA as its signer, and a signer built from Poseidon2 | Rust, C |
| [The Lean validators](systems/lean-validator-trust/) | Drivers that compile two validators written in Lean and compare their verdicts with the test chain's | Lean, Python |

Parts:

| Prototype | What it is | Main language |
|-|-|-|
| [The commit-first block proof](short-proofs/commit-first-block-proof/) | A hash-based final proof for a block, tuned for length and named for committing first to every carry of the hash's additions, run on the recursive design's block circuit | C++ |
| [The terminal block proof](short-proofs/recursive-backend-block-proof/) | A hash-based proof for a whole block, shorter still, with layers that prove the openings of the layer below | C++ |
| [The diversified KEM](delivery/diversified-kem/) | Lattice encryption with many unlinkable addresses under one key | C |
| [Shifted lattice keys](shared/shifted-keys/) | Four lattice signers that sign under a shifted key, the public key moved by $Ar$ for a short random $r$, and so let a wallet sign and prove in either order | Rust |
| [The AES proof signature](shared/aes-signer/) | A signature that proves knowledge of an AES key, and takes few hash calls to verify | C++ |
| [The wallet shell](shared/device-shell/) | Firmware for a signing device that keeps only its seed, around [any of our signers](shared/README.md#device-firmware) | C |
| [The light wallet](wallets/seed-chain-payment-recovery/) | A wallet that finds its payments from its seed, with private reads | Python, C |

Two tools may be useful on their own. [`lattice_size.py`](shared/lattice_size.py) estimates the hardness of an LWE or SIS instance by the core-SVP formulas of the Dilithium specification (for LWE, the primal attack), so that it can be compared with ML-DSA. [The Cortex-M4 emulator](shared/cortex-emulator/) estimates the cycles and memory that a signing device's firmware would need.

## Rerunning the programs

[REQUIREMENTS.md](../REQUIREMENTS.md) lists the tools and their versions. [`runs.tsv`](runs.tsv) gives the command behind every saved output and generated file, with the seconds that it took. [`check.py`](check.py) runs these commands in a copy of the code and compares the results with the saved files:

    python3 check.py keys/hash-ring-signature     # the runs of up to a minute in one folder
    python3 check.py full recursion               # every run under recursion/
    python3 check.py quick                        # all runs of up to a minute: about 8 hours in sum
    python3 check.py full                         # everything: about 165 hours in sum

The option `-j` sets how many commands run side by side. About two dozen folders need 10 to 75 GB of memory, as their READMEs say. A run that is short of memory fails or differs, so those folders may need `-j 1`. An output is *the same* if it agrees up to floating-point rounding. It *varies* if it differs only where the column `varies` allows: in counts that depend on fresh randomness, on the compiled program or on time. Two outputs of Python programs differ on AArch64, whose floating-point results are not the same bit for bit: `simulate.out` in `systems/logged-design/network` and `folds/shape.txt` in `short-proofs/single-challenge-proofs`. Cycle counts of firmware depend on the compiler's version. Times depend on the machine, so most saved outputs leave them out.

## What the tests are worth

[A table of mutants](mutants.md) lists the runs that alter a prototype, a circuit or a model in one place at a time, with counts of what the tests catch and miss. Across the 23 stored assembly files (73,000 lines), [tools/mutate](../../../tools/mutate/) draws [a sample of changes](../mutants.toml) from every routine. [`assembly_test.py`](shared/assembly_test.py) notices 7,610 of the 7,702 that assemble, through results, saved registers, crashes or a 30-second limit but not through cycles; the remaining 92 have [reasons](../mutants-survivors.txt). This sample omits assembly generated during a build or kept in headers, as well as the supervisor and the wipes of [the guarded signer](signing/aes-signature-residue-tail/guarded/). Our own ML-KEM, ML-DSA and SLH-DSA code is [run on published vectors](shared/standard-vectors/).

## Sanitizers, Miri and fuzzing

[`dynamic.sh`](dynamic.sh) runs part of the C, C++ and Rust under three tools; [`results/`](../results/) holds the runs.

    bash dynamic.sh sanitize recursive    # a design of sanitize.txt, or the rest of a folder such as keys
    bash dynamic.sh miri
    bash dynamic.sh fuzz c                # or another list of fuzz/

**Sanitizers.** [`sanitize.py`](sanitize.py) rebuilds the programs at `-O1` with the address and undefined-behavior sanitizers. It must first report 15 planted faults, after which it reruns rows of `runs.tsv` and compares the outputs. Local variables in C and C++ and heap memory start with a pattern, so an output that depends on unwritten memory is likely to differ. Of the 1,746 rows that can run compiled code, 900 are rerun, namely those that last up to five minutes and need no longer row, plus a few longer ones. Timings, some rows and builds that take long under the sanitizers, and the folders whose build needs compiled Lean, including those of the tower design, are excluded; [`sanitize.tsv`](sanitize.tsv) lists the rows excluded, added or built with fewer checks. Each record gives the share by folder, counting a row as seen only if a process left a log at its exit, a step that many programs skip. Rows that only run Python are rerun where another row needs their output; they are not in the share, but count as seen if Python started with the sanitizers' libraries.

The sanitizers do not cover assembly, firmware, others' crates or memory from `mmap`. The checks for leaks, use of a stack frame after its return and overflow in Rust are off. [`sanitize.supp`](sanitize.supp) turns one more check off by 84 patterns for files and functions, largely because the code indexes across the rows of an array, lets signed words wrap, shifts negative numbers, loads misaligned words or passes a null pointer to a copy of no bytes. The chain of the logged design is built without the checks for alignment and null arguments. All of this is undefined in C and works with these compilers on x86-64. The builds for [fuzzing](fuzz/) leave out further checks.

**Miri** interprets the 34 tests of [`miri.sh`](miri.sh): some fields, hashes and codes of the Rust provers, built for AVX-512 and GFNI. It is too slow for whole proofs and for the bulk kernels, and cannot follow calls into C.

**Fuzzing** runs [189 targets in parsers and verifiers](fuzz/) for five minutes each.

## Style

Sources are formatted to 120 columns by clang-format 18.1.3, rustfmt 1.99.1 and Black 26.10.1, with the settings of `.clang-format`, `rustfmt.toml` and `pyproject.toml` in this folder. Some programs hash, patch or number the lines of their own sources, for build identifiers and for planted faults. Those folders keep their own layout, and reformatting them changes their outputs.

Almost all assembly is generated by Python programs, and these programs are the text to review: roughly 8,000 lines of code generate about 220,000 lines for the Cortex-M4, AArch64 and x86-64. [`assembly_sizes.py`](shared/assembly_sizes.py) runs these generators, checks their output against the saved files, and prints [the sizes](shared/assembly_sizes.out), alongside those of seven files of assembly written by hand. It leaves out short inline assembly in C files and the small kernels that four test scripts put together. The entry points for AArch64 and x86-64 have landing pads, the instructions that mark a valid target where the processor restricts indirect branches (Arm's BTI, Intel's IBT). [`landing_pads.py`](shared/landing_pads.py) checks for them and runs the AArch64 code with BTI enforced. [`landing_steps.sh`](shared/landing_steps.sh) steps through the wide hash routines and a test of the round kernels for x86-64 under the rules of IBT and of a shadow stack.

## Credits

Many files use these published methods and constants:

- **Generators and mixers,** none of them cryptographic: [Marsaglia](https://doi.org/10.18637/jss.v008.i14)'s xorshift and [Vigna](https://arxiv.org/abs/1402.6246)'s multiplied form of it, xorshift64\*; SplitMix64, by [Steele, Lea and Flood](https://doi.org/10.1145/2660193.2660195); xoshiro, by [Blackman and Vigna](https://arxiv.org/abs/1805.01407); Knuth's 64-bit linear congruential generator; the FNV prime; and the finalizer of Appleby's MurmurHash3.
- **AES key expansion** with AES-NI uses the method of Gueron's white paper for Intel.
- **SHA-256 compression** with SHA-NI uses the state layout of Gulley et al., from Intel's paper on the SHA extensions.
- **Short forms of Keccak-f** draw the round constants from a one-byte register, like the Keccak team's compact code and [RFC 9861](https://www.rfc-editor.org/rfc/rfc9861), Appendix A. Some tests hold the team's value of the permutation on the zero state.
- **Entropy coders** for Gaussian coefficients use the rANS method of [Duda](https://arxiv.org/abs/1311.2540), in the streaming form that Giesen's ryg_rans made common.
- **Integral LLL** is Algorithm 2.6.7 of Cohen's *A Course in Computational Algebraic Number Theory*.
- **Reduction modulo $2^{64}-2^{32}+1$** has the form used in Plonky2.
- **Reduction modulo 3329** in vector code is the signed Montgomery reduction of [Seiler](https://eprint.iacr.org/2018/039), or Barrett reduction with the constant of CRYSTALS-Kyber. Some products by fixed constants use Shoup's precomputed quotients.
- **Reduction modulo the ML-DSA prime** subtracts the rounded quotient by $2^{23}$, as CRYSTALS-Dilithium does; two signers with other primes use the same step.
- **Carry-less products** on processors without the instruction use integer products of masked words, the method of Pornin's constant-time GHASH in BearSSL.
- **Bit transposes** swap blocks under masks, as in Warren's *Hacker's Delight*.
- **The model of a reduced lattice basis** in `lattice_size.py` is that of Appendix C of the Dilithium specification, with the rounding and counting conventions of [the CRYSTALS team's security estimates](https://github.com/pq-crystals/security-estimates).
