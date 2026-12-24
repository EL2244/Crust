# Leak tests

These tests cover the prototypes of trial decryption that are written to run in constant time. Taint tracking, which runs on every build but one, finds no branch or address that depends on a secret, except at the few places listed below. Timing tests on twelve server processors and Apple's M2 pass at [limits](../../results/timing/table.md) between 0.004% and 0.3% of a trial, with ten exceptions: three in the padding code on Ice Lake, three on AMD's Zen 4 and Zen 5, and four small differences of unknown cause. Of the AMD ones, two depend on the key unless speculative store bypass is disabled. Longer runs on AMD find three further differences. A limit is the smallest delay, in all calls of one class of inputs, that the test flags nine times out of ten.

The methods and tools are those of [tools/ct](../../../../tools/ct/README.md), which explains them and names their sources. They test rather than prove. The firmware for the Cortex-M4 and [the wallet prover](../../code/shared/wallet-proof/) have tests in their own folders.

## What is tested

| Adapter | Code | Operations | Builds |
|-|-|-|-|
| [scanner.cpp](scanner.cpp) | [the scanner for many ML-KEM keys](../../code/delivery/trial-decapsulation/) | a batch of 16 records | AVX2, SSE4, NEON and plain C, by GCC and Clang; two more NEON builds |
| [uniform.c](uniform.c) | [the padding code](../../code/shared/uniform-ciphertext/) | decoding, Lift, the inverse of Unc, comparison | three levels of optimization, by GCC and Clang, on both architectures |
| [diversified.c](diversified.c) | [the diversified KEM](../../code/delivery/diversified-kem/) and [its memo](../../code/delivery/one-key-kem-wallets/) | samplers, decoder, key, Addr, Enc, Dec, three readers | AVX-512, AVX2, SSE4, table scans, scalar and NEON, by GCC and Clang |
| [d87.c](d87.c), [star.c](star.c) | [D87 and the two-stage trial](../../code/delivery/lwe-diversified-addresses/) | sampler, decoder, key, Addr, Enc, Dec; loading 32 keys, and a trial over them | AVX-512, AVX2, and SSE4 for D87 |
| [many_key.c](many_key.c) | [the many-key KEM](../../code/delivery/delivery-and-authority/many-key-kem/) | table of 64 keys, Addr, Enc, Fill, one and four trials | AVX-512, AVX2 |
| [staged.c](staged.c) | [a light wallet's trials](../../code/sets/cell-light-clients/) | Dec and its two-stage form | AVX-512, AVX2, SSE4, NEON |
| [heap.c](heap.c) | glibc's allocator | `free` on the block before a key table | GCC, on both architectures |
| [rust/](rust/) | the Gaussian sets of [the cell prototype](../../code/shared/cell-prototype/) and of [the lattice-node design](../../code/systems/lattice-node-design/), and [the wrappers of ML-KEM](../../code/shared/sealed-cells/kem/) | sampler, key, Dec; Addr, Dec, padding | AVX2, and two for AVX-512 |

Addr, Enc, Dec and Fill derive an address, encrypt, try to decrypt and make filler, the bytes that stand in place of a ciphertext when there is nothing to send. Unc decodes a padded ciphertext, and Lift followed by the inverse of Unc writes one. MK, its padded variant MKs and KS are the wrappers of ML-KEM, which give a wallet several keys, its *scopes*. Forms S and K are [other ways to compute their Dec](../../notes/systems/sealed-cell-design.md#wrapped-ml-kem). D87 and the Gaussian sets are [other parameter sets](../../conventions.md#signatures-and-kems) of the diversified KEM.

In a trial, the expanded keys and the ciphertext are secret, and in Enc the seed is. The classes compared with valid payments, the reference, are filler, payments to others, altered and crafted ciphertexts, and fixed keys. Samplers and decoders also run separately, on special inputs. As shared libraries made per instruction set, the x86-64 builds are not the binaries timed on the pages.

We leave out ML-KEM key generation, which samples the public matrix by rejection, and the readers used only for comparison (form K and Dec as defined for the wrappers, the plain form of KS, the C prototype of the Gaussian sets and the scanner that re-encrypts under every key).

## Taint tracking

The builds without AVX-512 run under [Valgrind](../../../../tools/ct/valgrind/README.md) on both architectures; those for AVX2 and AVX-512 and the padding code for x86-64 also run under [steptaint](../../../../tools/ct/steptaint/README.md). In builds without masked loads, steptaint also requires that all secrets take one path. Because Valgrind does not execute Arm's SHA-3 instructions, the scanner's build that uses them has no taint test. Each tool reports all six leaks planted in the scanner, which runs in five public shapes. [results/taint](results/taint/) has the outputs.

No tool reports anything in any build apart from these places, which [accept.txt](accept.txt) and [rust/accept.txt](rust/accept.txt) name.

- **Branches that go one way.** In the Rust code, Lab, which reads the diversifier from a ciphertext and its seed, refuses a seed with one of its nine high bits set; the decoder clears those bits. The wrapper KS branches if a second scope accepts, which needs a single 16-byte tag under two keys.
- **Masked loads.** In AVX-512 builds the compilers select by loads under a secret mask, from the stack, a constant or the list of pairs. We assume that such a load reads its operand fully.
- **MXCSR.** On Ice Lake, vector multiplications [can run in operand-dependent time](../../../000002-fast-p521-p384/writeup/13-constant-time.md#mxcsr-dependent-timing) unless the control register MXCSR is 0x1fbf. It is set only by the diversified KEM. The timing test runs the others with the values that a caller leaves.
- **Work space** in static and thread-local memory holds secrets after a call.

On AArch64 the test is blind to shift counts and to the operands of multiplications. The disassembly shows that Clang's NEON code for the diversified KEM's decoder shifts a vector by a secret count of 0 or 1, with SSHL, which Arm lists among the instructions of fixed time in its mode of data-independent timing.

## Timing

Each operation ran in the widest build that a processor executes, on four cores of a shared host. [The table](../../results/timing/table.md) lists the processors and the limits; [results/timing](../../results/timing/) keeps every row along with each run's controls, code that has to pass and code that has to differ.

**What the test can see.** For calls of up to 10,000 cycles the limits lie between 0.03 and 5 cycles. Whole trials have limits of 2 to 4,400 cycles, most of them wide enough to hide a leak of a few cycles. Four rows are too noisy to support a claim. Of three leaks planted in the scanner, the test catches the first on eleven of the twelve servers and the second on ten. Only taint tracking finds the third, which reads a table at the index of the chosen key.

**The padding code on Ice Lake.** The time of GCC's code for the inverse of Unc depends on its input unless speculative store bypass is disabled (SSBD; [rows](../../results/timing/ice-lake-ssbd.csv)). The code stores a word that is nearly always zero and loads it again, which fits [the reload timing](../../../000002-fast-p521-p384/writeup/13-constant-time.md#reload-timing-on-ice-lake) of note 000002. For a sender this shows nothing, since the output is sent and determines the input. Forms S and K of Dec do not call the function, whereas Dec as defined runs Enc again and in doing so would call it on secrets. Unc in Rust computes the same word, and differs by about 100 cycles on one input. Dec of MKs, which starts with it, differs by about 50 on a ciphertext of zeros, and Dec of MK does not. With SSBD set, both pass in one run without controls. Unc reads only the ciphertext, which is public.

**Store bypass on AMD.** Dec of MKs differs under a detection key of zeros, by about 20 cycles on Zen 4 and 5 on Zen 5. Four trials of the many-key KEM differ on Zen 5 by 2.5 cycles r.m.s. among the classes. Longer runs reproduce these and reveal three more ([rows](../../results/timing/repeats.csv)): Dec of MK under the key of zeros on Zen 4 (12 cycles), Addr of MK on single random inputs on Zen 3 (30 to 80 cycles) and one trial of the many-key KEM among random inputs on Zen 5 (1.3 cycles). With SSBD set, all pass. For the many-key KEM, the limits of those runs are no smaller than the differences. Tables without the unused bytes described next show the same differences in Dec (rows named unpadded). One run left a flag of 2 cycles open for the sampler of L34 on Zen 3; two others pass.

**Beside the allocator.** The adapters hold the keys outside the heap, while the Rust wrappers and the scanner keep them in heap blocks. When glibc frees the block before such a block, the processor can speculatively read up to the first 32 bytes as addresses ([note 000004](../../../000004-fast-frodokem/writeup/5-constant-time.md#the-allocator)). For this reason both leave the first 64 bytes of their tables unused. [heap.c](heap.c) times that `free` on a block the size of a table, with glibc 2.39 and its cache of small blocks disabled ([rows](../../results/timing/heap.csv)). With the unused bytes it passes on all twelve servers, at limits between 0.05 and 0.25 cycle. Without them it differs on eight and is not settled on one; random coefficients differ among themselves on five. The wrappers' public keys, their hashes, the rejection seeds of KS and the scanner's copy of a long list lie in regular blocks, although the taint tests count them as secret. Where in its block a seed lies is up to the compiler.

**Small differences.** For four, no cause is known. A difference is *not settled* if it was flagged and new processes neither confirmed nor cleared it. We reran two of them in other virtual machines ([rows](../../results/timing/repeats.csv)).

| Processor | Operation | Difference | Repeats |
|-|-|-|-|
| Ice Lake | the scanner | 7 cycles r.m.s. among the kinds of record; 26 for small $u$, not settled | two pass, at limits of 43 and 20 cycles, on four and three kinds |
| Granite Rapids | Addr of the many-key KEM | 5 cycles on one input | two pass, one with SSBD set |
| Ice Lake | Fill of the many-key KEM | 0.07 cycles among random inputs, not settled | |
| Zen 4 | key expansion of D87 | 0.7 cycles of scatter among random inputs, not settled | |

**The clock on Zen 5.** On the constant-rate clock, four operations differ among their classes by 0.4 to 4 parts in 10,000; in one of these, a ciphertext of zeros is the shorter ([rows](../../results/timing/zen-5-clock.csv)). Because the difference is gone from three of the four when counted in core cycles, we attribute it to the clock frequency, which varies with power. For Zen 5 the table uses rows measured in core cycles wherever there are any; in each row the column `counter` records which clock was read.

**Crafted records.** With the scanner's record fixed at zeros, at zero $u$ or at small $u$, random and fixed keys run equally fast on Ice Lake, within limits of 21 to 27 cycles ([rows](../../results/timing/crafted.csv)).

## Running the tests

    export BLAKE3=...                                    # as in REQUIREMENTS.md
    bash build.sh out x86 && bash rust/build.sh out      # or: bash build.sh out arm
    bash taint.sh out valgrind /scanner-                 # or steptaint; the last argument picks builds
    bash time.sh out times scanner --cpus 1,2,3,4        # or crafted, parts, inverse, trials, diversified, rust; planted and heap hold controls that fail
    python3 ../../../../tools/ct/table.py ../../results/timing/[0-9]*.csv

From the note's folder, `./check.sh timing` runs all of this on a single machine, except for the groups crafted, planted, inverse and heap and the three kinds of record in [public.txt](public.txt). It fails if any of the other differences above shows up, and finishes as incomplete if long calls are too noisy. [The record](../../results/check-timing.txt) merges the taint runs for x86-64 and AArch64 and timing runs on x86-64, where four long calls of D87 and of the two-stage trial were too noisy. The builds need GCC, Clang with LLD, Rust and Python with numpy, scipy and mpmath. The taint runs need under two processor-hours in total; a group of timing tests needs 5 to 15 minutes on four cores. The Rust adapter builds a copy of the crates without the self-test and the counters of operations.
