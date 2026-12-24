# Tests for leaks

The programs here apply the [leak tests](../../../../tools/ct/README.md) at the root of the repository to our Rust crate ([terms](../../writeup/names.md)). On twelve processors, the timing test finds no dependence on secrets in whole operations, with limits of at most 207 cycles at 640-AES and 0.4% of an operation at the larger sets. In the routines and short functions, whose limits are largely below one cycle, it finds small [differences](#differences) between special and random inputs on Zen 5 and Granite Rapids. On x86-64, [taint tracking](#taint-tracking) finds no secret in a branch or an address apart from the declassified values.

## The timing test

The test compares the times of calls on special secrets with those on random ones, repeats what it flags in new processes, and inserts known delays to measure its *detection limit*, the shift that it flags nine times out of ten. A finer test checks whether 256 random inputs differ at all; its limit is the difference that it flags half of the time. [tools/ct](../../../../tools/ct/README.md#the-timing-test) describes the method.

    python3 -m venv venv; . venv/bin/activate; pip install -r ../../../../tools/ct/requirements.txt
    make -C ../../../../tools/ct; ./build.sh          # out/ARCH/0..7/whole.so and parts.so
    ./time.sh GROUP OUT 1,2,3,4 "Zen 4" [OPTION...]   # 8 to 20 minutes on four cores
    ./summary.py --collect RUN=OUT...                 # results/cells.csv and flags.csv
    ./summary.py --write                              # RESULTS.md; --check compares it

The main run of this test has five groups. `codec` and `routines` cover single functions, while `small`, `middle` and `large` cover complete operations. These, with `planted` (a planted fault) and `padded` and `bare` (the allocator), run on every processor. Four longer or narrower runs examine single effects: `repeat` on three processors, `copy` on Granite Rapids with and without `--ssbd`, `keccak` on Zen 3 with and without `--options=-a`, an option that counts core cycles, and `cycles`, the `routines` group run with that option on Zen 5. Where a long operation is too noisy, its group runs with `--rounds 2`. [summary.py](summary.py) lists the runs and the names of the processors.

### What is timed

[whole.rs](whole.rs) calls the public interface of the release build. The main run times key generation, loading of a stored key, encapsulation and decapsulation at the six FrodoKEM sets, and loading from seeds and the repeated decapsulation at 640-AES. [parts.rs](parts.rs) is compiled into a copy of the crate and calls single functions at n = 640, or, where the code differs, at more sizes, with MXCSR and DIT set as during an operation and with the routines that the crate selects for the processor. The Keccak routine with the SHA-3 instructions, selected on none of the twelve, is timed on Neoverse V1 and V2. The routines that expand A with SHAKE128 read only public data and are timed as part of whole operations. The inputs are drawn by [classes.py](classes.py), in classes of special values. In the table, d bounds the entries of Sᵀ.

| Operation | Special inputs |
|---|---|
| key generation, loading from seeds | seeds: fixed, zeros, ones, one bit, repeated words |
| loading a stored key | s as above; Sᵀ as in the products |
| encapsulation | the message, as the seeds |
| decapsulation | valid ciphertexts of special messages; one bit changed in c1, in c2 or in the salt; zeros; ones; a ciphertext for another key; a key with all entries of Sᵀ 0, d or −d; one fixed key and ciphertext |
| decapsulation after that of the zero ciphertext (`repeat`) | c1 = 0 with the same message and salt as in the call before; one bit or all bits of the message changed; a fresh message; a fresh salt |
| matrix products, range check, addition of noise | entries all 0, 1, −1, d or −d, of one sign, at both ends, uniform, sparse, half zero; the reference follows the error distribution |
| sampler | words at and above the steps of the table, words that give zero, and the patterns below |
| decoding | differences that are messages with noise, or lie where the rounding turns |
| comparisons, selection | equal, or different in the first, the last or the top bit |
| Keccak, hashes, encoding, packing, check of a draw | zeros, ones, single bits, runs, sparse, dense, repeated bytes and words |

All keys of a process share z, since seedA is declassified. Because the crate refuses a draw with 16 aligned zero bytes, such a block gets one bit set.

### Results

The processors are shared cloud machines ([models](results/machines.csv)); N1, V1 and V2 are the Neoverse cores of Graviton 2, 3 and 4. Times are taken from the constant-rate counter and converted to cycles. The table gives the ranges of the limits in cycles. [RESULTS.md](RESULTS.md) lists the limit for each operation on each processor, and [cells.csv](results/cells.csv) all columns, including those of the finer test and of the controls.

| processor | short calls | x86-64 AES products | loads | other operations, AES | other operations, SHAKE | largest share of a whole operation |
|---|--:|--:|--:|--:|--:|--:|
| Cascade Lake | 0.032 to 0.8 | 106 to 212 | 2.1 to 17 | 38 to 3,953 | 1,237 to 3,528 | 0.15% |
| Ice Lake | 0.027 to 0.28 | 20 to 27 | 2.5 to 9.4 | 7.9 to 1,588 | 590 to 21,330 | 0.39% |
| Sapphire Rapids | 0.04 to 0.49 | 16 to 23 | 2.9 to 9.6 | 13 to 478 | 433 to 13,900 | 0.37% |
| Emerald Rapids | 0.036 to 0.47 | 20 to 22 | 2.9 to 6.1 | 13 to 515 | 294 to 13,940 | 0.37% |
| Granite Rapids | 0.035 to 0.87 | 5.8 to 15 | 4.2 to 8.6 | 16 to 190 | 27 to 1,675 | 0.075% |
| Zen 2 | 0.23 to 0.62 | 20 to 43 | 3.6 to 23 | 17 to 5,338 | 2,925 to 20,750 | 0.35% |
| Zen 3 | 0.24 to 0.59 | 23 to 25 | 5.9 to 36 | 102 to 1,457 | 1,396 to 5,184 | 0.17% |
| Zen 4 | 0.28 to 0.45 | 8 to 13 | 2 to 6.5 | 29 to 574 | 578 to 4,190 | 0.13% |
| Zen 5 | 0.31 to 0.5 | 9.1 to 11 | 2.7 to 8.2 | 15 to 141 | 89 to 2,015 | 0.075% |
| N1 | 0.12 to 1.6 |  | 6.2 to 28 | 16 to 451 | 485 to 2,312 | 0.03% |
| V1 | 0.023 to 1.4 |  | 4.4 to 21 | 80 to 2,124 | 582 to 2,373 | 0.17% |
| V2 | 0.034 to 1.5 |  | 2.2 to 17 | 80 to 884 | 989 to 3,232 | 0.12% |
| all | 0.023 to 1.6 | 5.8 to 212 | 2 to 36 | 7.9 to 5,338 | 27 to 21,330 | 0.39% |

The main run has 644 rows, one per operation and processor. All 312 rows of whole operations pass, as do 325 of the 332 others. Of the rows of whole operations, 180 have no limit for a delay in only a share of the calls, and 15 have none for differences among single inputs.

The test finds a planted fault and a known effect. [early-exit.sh](early-exit.sh) stops the comparison of ciphertexts at the first difference, the leak that Guo, Johansson and Nilsson exploit ([CRYPTO 2020](https://eprint.iacr.org/2020/743)). With this fault, decapsulation differs at 640-AES on all twelve processors and at 1344-SHAKE on eight. Without the [setting of MXCSR](../../writeup/5-constant-time.md#multiplications-and-mxcsr), the product with stored rows differs on Ice Lake by 0.2 cycle in 1,400, and also among random matrices. That run is on a machine with two threads per core. Of two runs with one thread per core, one finds the effect only as a delay in a share of the calls, and the other passes.

The longer run `repeat` looks for a time that depends on whether loaded words repeat, which [note 000002](../../../000002-fast-p521-p384/writeup/13-constant-time.md#reload-timing-on-ice-lake) reports on Ice Lake. No class differs. For 640-AES, 976-AES and 640-SHAKE the limits are 8, 15 and 19 cycles on Ice Lake, 9, 151 and 23 on Granite Rapids, and 8, 21 and 58 on Zen 4. The Ice Lake figures come from the quietest of three runs, which all pass; the other two reach only around 1,000 cycles at 640-SHAKE. In the longer run `keccak`, both permutations pass on Zen 3, at limits of 0.2 cycle by the constant-rate counter and 0.01 in core cycles.

### Differences

- *Zen 5.* On matrices whose entries are equal, largely zero or of one sign, the products run faster, by up to 1.1 cycles in 690 for stored rows (the median, in [flags.csv](results/flags.csv); 0.93 in the trimmed mean) and 32 in 91,000 for the AES products. The range check differs by 0.12 of 660 cycles, as a root mean square over the classes. In core cycles (`--options=-a`), every call passes, with limits of 0.03 to 0.4 cycle, and 5.2 for the AES products. This agrees with a clock frequency that follows the data, like the one in [note 000002](../../../000002-fast-p521-p384/bench/ct/README.md#two-clocks-on-zen-5). The test's control, arithmetic in registers alone, also differs there, by 0.06 to 0.09 cycle in 5,000 in the finer test but not in core cycles.
- *Granite Rapids.* In the longer run `copy`, three functions that pass once over 10 or 20 KB (the range check, the addition of noise and the long comparison) differ by 0.13 to 0.2 cycle out of 340 to 910, with and without speculative store bypass disabled (SSBD). The last two also differ in the main run. A control (`unread`) runs the range check on fixed data after the test has copied the input. Since it differs as much as the range check, the copy can account for the difference. The cause is not identified here.

In these calls random inputs do not differ among themselves in the finer test, at limits below 0.1 cycle, and 2 for the AES products.

### Beside the allocator

[allocator.rs](allocator.rs) times `free` on the neighbour of a block that holds secrets ([chapter 5](../../writeup/5-constant-time.md#the-allocator)): the block before a loaded key, before and after a 24-byte shared secret, and before a 4 KiB buffer. Each call frees eight more blocks, which merge with free neighbours, in an order independent of the input. The special inputs are zeros, noise entries, addresses in the process, such addresses with other bits above the lowest 48, and words shaped like user, kernel or tagged addresses. For the block after a shared secret, the stored word is the offset that leads to such an input. [allocator.sh](allocator.sh) builds this program on the crate (group `padded`) and on a copy whose blocks have no unused ends (`bare`); both groups run with glibc 2.39, without its cache of small blocks.

All 48 rows of `padded` pass, with limits of 0.05 to 0.44 cycle for buffers and 0.26 to 3.2 for the key; in the finer test they are at most 0.11 and 0.5.

Of the 48 rows of `bare`, 21 differ, on every processor except Cascade Lake and Ice Lake, and three have flags that the repetition neither confirmed nor cleared. The buffer differs on nine processors, the block before a shared secret on six, the key on four and the block after a shared secret on two. The time differs on eight processors for words that are zero or resemble addresses, by up to 0.8 cycle in the trimmed mean and by up to 8 cycles for zeros on Neoverse V1. On Zen 3 single inputs stand out. [RESULTS.md](RESULTS.md#blocks-without-unused-ends) lists the classes of 18 rows; the other three differ in the finer test alone. Random inputs differ from one another in that test on Zen 2 (the key, by 0.2 cycle, and the block after a shared secret) and on Zen 5 (the blocks before a shared secret and before a buffer, by 0.07 cycle).

The limit of `padded` exceeds the difference in `bare` for the block before a shared secret on N1 and Granite Rapids, for the key on Zen 4 and for the classes of the buffer on Zen 3.

### Limits

A pass holds for the classes, processors and build that were run, with warm caches, down to the limit. Because interrupts and other tenants make the limits coarse for operations of more than a million cycles, the finer evidence comes from their parts. The functions written in Rust are compiled for parts.rs apart from the operations that may inline them. The test supplies the random bytes, trains no prefetcher and leaves out the eFrodoKEM sets, which run the same routines. [trees.txt](results/trees.txt) names the source tree that was timed.

## Taint tracking

Two shared tools run here: `steptaint`, which follows secrets on an x86-64 processor itself, and `scan`, which checks registers, stack and heap for what a call leaves. In the release build, with no routine substituted, secrets on x86-64 reach a branch or an address only at the [declassified values](../../writeup/5-constant-time.md#declassified-values); on both architectures an operation leaves nothing that depends on them except its result and, after key generation, the public key.

[taint.rs](taint.rs) has 108 operations at the twelve parameter sets: generation, loading from both forms, the three refused loads (range, hash and seed form), and encapsulation and decapsulation with and without a closure. [configuration.rs](configuration.rs) makes the crate choose the routines of each of the eleven [configurations](../../tools/ct/README.md#cases-configurations-and-builds). Besides treating private keys and random draws as secret, a first run checks MXCSR and any residue. A second run, of the 84 operations that read a public key or a ciphertext, adds these to the secrets. [taint-accept.txt](taint-accept.txt) lists, with reasons, what may be reported; [brief.py](brief.py) bounds how many accepted branches an operation may contain.

    bash build.sh
    make -C ../../../../tools/ct/steptaint; make -C ../../../../tools/ct/scan
    bash taint.sh steptaint    # AVX-512 VNNI and VAES; about 7 processor-hours
    STEPTAINT_KINDS=1 STEPTAINT_LOADS=plain bash taint.sh steptaint | ./forms.py
    bash taint.sh scan [CONFIGURATION...]    # on a processor of the architecture; the first run alone
    python3 plant.py build && python3 plant.py run

| tool | configurations | operations | record |
|---|---|---|---|
| steptaint | aesni vaes clx icx spr gnr zen4 | 1,344 | [taint-steptaint.txt](results/taint-steptaint.txt) |
| scan | all eleven; aarch64 with DIT and SHA-3 | 1,188 | [taint-scan.txt](results/taint-scan.txt) |

[forms.py](forms.py) lists, from the first run, the instructions that read a secret, those of them that are absent from Intel's list of instructions with data-independent timing, and the [plain loads](../../writeup/5-constant-time.md#reloads-on-ice-lake) of words that depend on a secret in the configuration `icx` ([record](results/taint-forms.txt)).

[plant.py](plant.py) builds copies for x86-64 with faults ([record](results/taint-planted.txt)). A branch at the entry of each of the 24 routines is reported, which shows that all 24 ran on tainted data. The same goes for a branch in the compiled Rust next to a declassified test, and for the removal of MXCSR and of the clearing of stack and registers. The crate clears secrets planted in k3, zmm31 and the stack. The result holds for this compiler and build, if the tools' rules are sound. The first detection of the processor and the kernel's random source do not run.
