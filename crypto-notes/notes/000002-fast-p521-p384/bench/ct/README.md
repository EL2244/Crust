# Timing tests and leakage probes

The programs in this directory measure whether secret inputs are visible in the running time of the P-384 and P-521 code of [this note](../../README.md), on thirteen server cores and on Apple's M2 and M4. They test our [C and Rust implementations](../../code/small/README.md) and our [Go implementation](../../go/README.md). Almost every operation passes the timing test. A few differences persist across repeated runs, and nearly all of them are in compiled code. They are at most 11 cycles in size, larger in single processes, and none has led to key recovery. Separate probes find that the prefetchers of Granite and Emerald Rapids and of Apple's cores can follow secret words. The measurements are collected here, while [chapter 13](../../writeup/13-constant-time.md) explains the effects and the coding rules that avoid them.

The test is modelled on dudect [1]. It times calls on special secrets, which are grouped in *classes* such as a single bit or a run of ones, and compares these timings with those of calls on random secrets. Delays of known size are also inserted among the random inputs. For every operation the test reports the smallest delay it would have detected, which is the test's *detection limit* for that operation. A pass does not demonstrate that the code is constant time. It holds for the input classes tried, on the processor tested, down to that limit. A *finer* test uses no classes and asks whether random inputs differ among themselves. A *series* is one run of this test over several processes, and a *long series* uses more of them.

The [method](#method) applies beyond these curves. The sampler for C and Rust and the statistics are [shared tools](../../../../tools/ct/README.md) of this repository, and testing other code requires nothing more than classes written for that code and an adapter that describes its operations.

A [*backend*](../../code/small/MACHINE.md#backends) is the arithmetic code for one kind of multiplier. The *portable* backend is compiled, and the others are in assembly. In the C and Rust implementations a backend interprets [bytecode programs](../../code/small/MACHINE.md#bytecode-programs), and a [*routine*](../../code/small/MACHINE.md#routines) is a whole scalar multiplication in the assembly that the two share. SSBD in the table indicates that speculative store bypass is disabled; DIT is the mode under which Arm lists instructions as data-independent in time ([where our code sets it](../../writeup/13-constant-time.md#dit-and-landing-pads-on-arm)).

| measurement | finding |
|---|---|
| [special secrets against random ones](#results) | The shared assembly passes in all 1,708 rows, at [limits](#the-c-and-rust-implementations) of 0.15 to 1,100 cycles (without SSBD or a busy sibling thread, taking the smallest of repeated runs). Each row is one run of an operation and backend in one setting, and 367 of the rows involve a routine. On P-384 the portable C differs for some classes by 2 to 7 cycles on Ice Lake without SSBD and by up to 11 on Zen 4 with it, and the portable Rust differs for some classes by up to 5 on Zen 3 with it. In the 737 rows of Go no complete call differs, although inversions timed in isolation differ by up to 1.2 ([all differences](#confirmed-differences)). |
| [random secrets on Zen 3, Zen 4 and Zen 5](#loaded-words-as-addresses-zen-3-and-zen-4) | No long series of key generation and signing differs in the shared assembly. In a build [without its rule on loaded words](#the-shared-assembly-with-and-without-the-rule), 41 of 50 series of bytecode programs differ, by up to 12 cycles. The portable C and Rust [differ](#long-series) in 11 of 32 calls on Zen 3 and Zen 4, by up to 3.4 cycles, ten of them under SSBD. Go differs in three of 250 series, all on Zen 3 without SSBD, by 0.8 to 1.0, and on Zen 4 without SSBD in a few further series of signing with no random bytes or the same ones, by 0.1. |
| [single processes](#single-processes) | A process *varies* when random inputs differ in a way particular to it. None varies in the shared assembly. A few vary in the portable C and Rust (39 of 3,808 and 14 of 4,256 on Zen 3 and Zen 4, by up to 30 and 57 cycles) and in Go's assembly backends (8 of 12,976 on these cores, by up to 6.8 cycles). More vary in Go's portable backend of P-384 on Zen 3 without SSBD (31 of 576, by up to 15 cycles). In a few processes of Go with IFMA on Zen 4, the time of signing [follows a byte](#long-series) of the input, by up to 6.5 cycles without SSBD; in longer processes by up to 5.2, or 10 with the same random bytes in all inputs, and under SSBD by up to 4.9. |
| [signing and inversions on Zen 5](#two-clocks-on-zen-5) | As measured by the constant-rate counter, nonces of a single bit are faster by 0.2 to 0.4 cycle in C and Rust and by 0.3 to 0.7 cycle in Go, and inversions differ by up to 1.1 cycles (1.2 in the main run). Counts of core cycles show no difference, at limits of 0.15 to 0.7. |
| [plain loads on Ice Lake](#plain-loads-on-ice-lake) | A control that reloads stored words with plain loads differs. A build of the shared assembly that uses plain loads instead of indexed ones does not differ, at limits from 0.5 cycle. |
| [prefetcher of Granite and Emerald Rapids](#data-dependent-prefetchers) | Once other code has trained it to take loaded words as addresses, it follows secret words in mulx, in the portable C and Rust and in Go, and, after a small share of calls, in avx2. It does not follow them in ifma, the backend that C and Rust select on these cores. Without such training, it follows some secret words in the portable C and in Go. On Granite Rapids it also follows some in mulx on P-521 from the Rust implementation, at a few places of the stack, and in one run of the portable Rust. No run under SSBD shows this; not every setting was run under it. |
| [prefetcher of Apple's M2 and M4](#apple-m2-and-m4) | C, Rust and Go keep the points of an ECDH peer at a [random scale](../../writeup/04-variable-base.md#random-scale), a common denominator derived from a seed. A probe that plays the peer and runs on the same machine tells keys apart when it knows the seed, but not when the seed is fresh. It does so on the M2 with DIT set (C and Rust; Go has no rows there) and on the M4 only with DIT clear. C and Rust are probed without [stored peer tables](../../writeup/04-variable-base.md#stored-peer-tables) (tables for a peer's point, computed once and kept). |
| [points solved for the key](#solved-points) | ECDH is not flagged in any row when the peer chooses points so as to put a zero into the arithmetic for some keys. |
| [taint tracking](#taint-tracking) | Valgrind and steptaint follow secrets through the executed instructions. In the traced calls, the only branches on secrets are those on rejections (a key out of range, for example) and on finished results (signatures and public keys), and no address depends on a secret. |

## Limitations

Limits are always expressed in cycles, and a longer call gets a larger limit ([Figure 13.4](../../writeup/13-constant-time.md#timing-tests)). On a quiet host, the limits for the shared assembly are a few cycles for signing and tens of cycles for ECDH. Portable code and busy hosts raise them considerably. The known processor effects are a few cycles in size (more in [single processes](#single-processes) of compiled code). In a long call such as ECDH they may therefore fall under the limit. When that happens, the claim is based on the coding rules of chapter 13, on [the Lean proofs](../../proofs/README.md), which hold in a model of the processor, and on tests of the short parts of the call.

The test does not catch:

- special values outside every class that random inputs take less than roughly once in a thousand;
- small differences confined to a few members of a class;
- slow effects through power and clock frequency, since the random order and [the subtraction of the neighbours' median](#statistics) remove them;
- predictors that need more than one repetition;
- effects of cold caches and powered-down vector units, because each call directly follows the one before;
- anything an observer of caches, ports or power can measure.

## Results

Few of the rows counted below differ, and none in the shared assembly. A row of the result files is one run of an operation in a backend and a setting. It *passes*, *differs* (a difference reappears in fresh processes), is *open* (a difference is neither confirmed nor cleared) or is *noisy* (the inserted delays are not detected, and no claim is made); Method states [the rule](#detection-limits). The table does not count the [controls](#controls), small functions with known timing behaviour. [counts.py](counts.py) computes most row counts and limit ranges on this page ([counts.txt](results/counts.txt)).

| code | operations | cores | rows | differ | open | noisy |
|---|---|---|--:|--:|--:|--:|
| [shared assembly](#the-c-and-rust-implementations), from C and Rust | key generation, signing, ECDH with and without stored peer tables; on the servers the further calls on secrets, and on some the inversions alone | 13 servers, Apple M2 and M4 | 1,708 | 0 | 0 | 0 |
| portable C and Rust | the same; the further calls for eight keys or signatures only in C | the same | 845 | 19 | 3 | 0 |
| [Go](#the-go-implementation) | key generation, signing, ECDH with and without stored peer tables; on the servers also both inversions and the product modulo n alone | 12 servers, Apple M4 | 737 | 8 | 0 | 15 |

The table does not include the runs that find more differences: the [runs by two clocks](#two-clocks-on-zen-5) on Zen 5 and the [long series](#long-series) of the finer test.

The sections below use a few more terms. A secret can *shift* all calls of a class, or it can make some of them *late*. *Scatter* is a difference among random inputs that recurs in both halves of the calls ([statistics](#statistics)). A *link* is one of several builds of the same code, differing in padding and order ([sampling](#sampling)). The `switch` column of the result files marks the rows that ran with a processor control enabled:

- SSBD disables speculative store bypass for the thread, and "by AroundSecrets" means that it is set through [the Go implementation's hook](../../go/README.md#disabling-speculative-store-bypass) around its work on secrets;
- DOITM is the mode under which Intel lists instructions as operand-independent in time;
- DDPD_U disables Intel's data-dependent prefetcher.

### Confirmed differences

The two tables list, in cycles, the differences found in calls of the implementations. Differences by class recur in fresh processes, and their sizes are the shifts in the repeats ([flags.csv](results/flags.csv) contains the first estimates and the repeats, but for signing and the inversions of the assembly on Zen 5 the sizes are the first estimates, in [clocks-zen-5.csv](results/clocks-zen-5.csv)). The other entries are less well supported: most long series of Go ran once, and the counts of processes that [vary](#single-processes) or whose time [follows a byte](#long-series) of the input were not confirmed one by one ([stale.csv](results/stale.csv) contains the long series and followed bytes, and [within.csv](results/within.csv) contains the single processes).

In the C and Rust implementations, every difference on a core other than Zen 5 is in the portable code.

| code, core | call | without SSBD | under SSBD |
|---|---|---|---|
| portable C by gcc, Ice Lake | key generation, signing and ECDH with stored peer tables, P-384 | 2 to 7 more out of 97,000 to 108,000, in two runs, mostly for alternating bits, repeated digits of four bits, runs of 4 to 20 equal bits and opposite neighbouring digits of the [signed comb](../../writeup/A-lifting.md#design-of-the-c-and-rust-implementations); runs at limits of 23 and above pass | pass, at limits of 1.8 to 2.6 |
| portable C by gcc, Zen 4 | the same | pass, at limits of 2.6 to 3.4; random keys differ by 0.4 in one of two long series of key generation | 2 to 11 more for about thirty classes in key generation and signing, in two runs, and for fewer in a third; random inputs differ by 1.8 to 3.6 in all three calls |
| portable C by gcc, Zen 3 | key generation and signing, long series | none | random inputs differ in one of two series by 0.8 in key generation on P-384 and by 1.4 in signing on P-521 |
| portable C by gcc, Zen 3 and Zen 4 | the same, single processes | 18 of 1,792 vary, by 5.2 to 30 | 21 of 2,016 vary, by 5 to 7.8 |
| portable Rust, Zen 3 | key generation and signing, P-384 | pass, at limits of 2.6 and 3.2 | 3 to 5 fewer for 2 and −2, in one run (none in runs at limits of 9 and above); random inputs differ by 1.4 to 2.7 |
| portable Rust, Zen 3 and Zen 4 | key generation and signing, long series | none; 9 of 1,792 processes vary, by 4.3 to 14 | random inputs differ by 1.2 to 3.4, on Zen 3 for both curves and on Zen 4 for P-521; 5 of 1,344 processes vary on Zen 3, by 7.3 to 57 |
| ifma, Zen 5, from C and Rust | signing, [by the constant-rate counter](#two-clocks-on-zen-5) | 0.2 to 0.4 fewer for nonces of a single bit; none in core cycles | not run |
| ifma, avx2 and mulx, Zen 5 | inversions alone, by the same counter | 0.4 to 0.8 fewer for zero and some patterns; none in core cycles | not run |

On Ice Lake, portable C built with clang passes these calls at limits of 2.6 to 3.4, and portable Rust passes them at limits of 4.4 to 5.8, within the range of the differences in gcc's build; on P-521 the limits of gcc's build start at 8.9, above them. The differences are consistent with a known effect. On that core, how long a reload takes depends on the stored word ([../uarch](../uarch/README.md#stored-words-on-ice-lake)), and it is the compiler that chooses when secrets are reloaded. On Zen 3 and Zen 4, the differences match [the effect of loaded words](#loaded-words-as-addresses-zen-3-and-zen-4) and are not traced to a word. Only the finer test shows one more difference: key generation on P-521 in portable Rust on Zen 4 under SSBD differs by 1.3, as in the long series. Three rows, all on P-384 on Zen 3, are open: signing and ECDH with stored peer tables in Rust under SSBD, and key generation in C without SSBD, which shows a scatter of 5 in one run (only in small.csv) and passes at a limit of 2.5 in a longer run.

| Go, core | call | without SSBD | with SSBD by AroundSecrets |
|---|---|---|---|
| avx2, Zen 3 | ECDH with stored peer tables, P-521, default build, long series | random keys differ by 1.0, at a limit of 0.31; 3 of 192 processes vary, by 4.3 to 6.8 | none; no process varies |
| ifma, Zen 4 | key generation, signing and ECDH with stored peer tables, single processes | 5 of 4,592 vary, by 1.4 to 6.5; eight follow a byte of the input in signing | none of 3,968 varies; one follows a byte, as by chance |
| ifma, Zen 4 | signing, P-384, [longer processes](#long-series) | 5 of 104 processes vary, by up to 2.3; five follow a byte | 1 of 208 processes varies, by 2.9; nine follow a byte |
| ifma, Zen 4 | signing with [the same random bytes](#long-series), P-384, longer processes | random inputs differ by 0.12 in one of four series; 9 of 208 processes vary, by up to 3.3; 14 follow a byte | 2 of 416 vary, by up to 1.6; eleven follow a byte |
| ifma, Zen 4 | [deterministic signing](#long-series), long series | random inputs differ by 0.1 in two of five series on P-384; 3 of 1,716 processes vary, by up to 1.4; five follow a byte | none; no process varies; one follows a byte, as by chance |
| portable backend, Zen 3 | key generation, signing and ECDH with stored peer tables, P-384, long series | random inputs differ by 0.8 in key generation and signing; 31 of 576 processes vary, by 6.3 to 15 | pass, with estimates of 0.6 at limits of 0.66 and 0.75; no process varies, at limits of 9.6 to 15 |
| ifma, Zen 4, x86-64-v3, a control with [the scalar first](#the-first-word-of-a-key-in-go) | ECDH with stored peer tables, P-384, long series | random keys differ by 0.21 and 0.12 on two hosts | 0.15 and 0.12 |
| ifma, Zen 5 | signing with a given nonce, [by the constant-rate counter](#two-clocks-on-zen-5) | 0.3 to 0.7 fewer for nonces of a single bit; none in core cycles | not run |
| ifma, Zen 5 | all four inversions alone, by the same counter | 0.3 to 1.2 fewer, out of 5,600 to 6,700, for small values, their negatives and inverses, single bits and some patterns; random inputs differ by 0.06 to 0.09 | not run |
| sve2, Neoverse V2 | inversion modulo p alone, P-521 | 0.15 to 0.19 more, out of 6,830, for 0 in two runs and for alternating bits in one; neon passes, at a limit of 0.21 | not run |

We do not know the cause of the differences on Zen 5 and Neoverse V2.

### The C and Rust implementations

All 1,708 rows in assembly pass, and 367 of them run one of the fourteen routines on secrets. Of the 845 rows of portable code, 19 [differ](#confirmed-differences), in nine calls on Ice Lake, Zen 4 and Zen 3, and 3 are open ([small.csv](results/small.csv)). The portable rows time the portable backend in builds that include the assembly. C built without the assembly is not timed; on x86-64 such a build lacks the [64 zero stores](#long-series) that start each call on a key or nonce.

The limits below omit rows with SSBD or a busy sibling thread, and an operation that ran more than once in one build is represented by the smallest of its limits. Timing of ECDH [from the first use of the key](#sampling) starts just before the part of the call that loads the key. Over all cores the limits are, in cycles:

| operation | assembly | portable code |
|---|--:|--:|
| signing | 0.93 to 130 | 3.2 to 280 |
| ECDH from the first use of the key | 1.6 to 140 | 14 to 1,100 |
| key generation, ECDH with stored peer tables | 0.51 to 110 | 2.5 to 240 |
| the calls on eight keys | 3.4 to 1,100 | 30 to 2,400 |
| the inversions alone | 0.15 to 1.5 | 0.2 to 1.7 |

For each core, the next table gives the limits for signing / ECDH from the first use of the key, each as a range that spans both curves, the compilers and, for ECDH, random and fixed points.

| | selected backend, with its routines | other settings in assembly | portable C and Rust |
|---|---|---|---|
| Granite Rapids | 3.1 to 12 / 2.9 to 15 | 3.1 to 18 / 4.2 to 53 | 12 to 70 / 26 to 180 |
| Emerald Rapids | 3.3 to 6.1 / 3.5 to 96 | 3.7 to 10 / 3.9 to 66 | 10 to 100 / 30 to 140 |
| Sapphire Rapids | 3 to 7.6 / 29 to 51 | 4.8 to 47 / 9.4 to 61 | 16 to 280 / 35 to 1,100 |
| Ice Lake | 1.6 to 23 / 3.7 to 26 | 5.1 to 28 / 3.3 to 83 | 3.4 to 36 / 35 to 530 |
| Cascade Lake | 11 to 18 / 30 to 73 | 13 to 26 / 17 to 120 | 13 to 55 / 32 to 120 |
| Zen 5 | 1.1 to 1.9 / 1.6 to 2.9 | 0.93 to 3.1 / 1.8 to 9 | 5.3 to 16 / 16 to 67 |
| Zen 4 | 1.9 to 3.4 / 2.3 to 6.4 | 2.3 to 13 / 2.6 to 55 | 3.4 to 28 / 50 to 110 |
| Zen 3 | 5.4 to 9.1 / 16 to 120 | 6.3 to 13 / 14 to 26 | 3.2 to 36 / 38 to 110 |
| Zen 2 | 6.1 to 8 / 52 to 130 | 6.2 to 56 / 18 to 58 | 9.8 to 34 / 68 to 210 |
| Neoverse V2 | 1.2 to 4.7 / 5.8 to 87 | 2.1 to 130 / 3.6 to 140 | 4.6 to 140 / 17 to 120 |
| Neoverse V1 | 3.5 to 24 / 17 to 37 | 6 to 41 / 20 to 30 | 8.5 to 62 / 21 to 97 |
| Neoverse N1 | 3.1 to 5.7 / 8.2 to 16 |  | 11 to 23 / 33 to 84 |
| Neoverse N3 | 13 to 16 / 2.7 to 19 | 3.7 to 10 / 2.6 to 11 | 7.1 to 12 / 14 to 22 |
| Apple M2, performance cores | 4.5 to 18 / 10 to 20 |  | 6.2 to 13 / 17 to 29 |
| Apple M4, performance cores | 3.5 to 17 / 11 to 23 |  | 5.7 to 34 / 18 to 58 |

These limits apply to a shift of all calls. The limit for late calls or for a scatter is missing from 1,131 of the passes, 362 of them for ECDH on random points. The finer test flags 12 of its 2,191 series, all in portable code on Zen 3 and Zen 4 under SSBD and in calls that [differ](#confirmed-differences). It flags none of the 218 series of the assembly on Zen 3 and Zen 4, at limits of 0.036 to 920 cycles; [long series](#long-series) reach lower limits.

<details><summary>Builds, operations and hosts</summary>

- Builds use gcc 13, clang (version 18 on the servers) and rustc 1.99.0-nightly. The values in the column `setting` are names from [backend.h](backend.h): *selected* is what `fastp_cpu` detects, *plain* is the same without routines, and each of the others names a backend. The columns `field` and `routine` record what runs under each setting. Not all builds run on all cores.
- ecdh_key and ecdh take a random point, and ecdh_fixed_key, ecdh_fixed and multiply take a fixed one, each with a new seed in each call. ecdh_with works from one peer's stored tables, and ecdsa_sign receives its nonce. keys8 and sign8 are the further calls on eight keys, fe_inv is the inversion modulo p, and sc_inv is the inversion modulo n ([inverse.c](inverse.c)).
- There are no classes specific to the digest or the seed. Computing stored peer tables, the [other methods and layouts](../../code/small/C.md#other-methods-and-layouts) and changing stored tables from call to call are not timed.
- Most rows come from eight processes of 18 to 60 seconds. In cases where a limit was large or a difference was expected, extra rows have up to 32 processes and up to 100 seconds. A noisy row that passed when repeated is left out.
- On cores that support DIT, it is set. The servers are shared hosts. AMD's cores count core cycles (RDPRU), and on the other cores cycles are converted from time. Rows under SSBD, for multiply (limits of 2.3 to 160 in assembly) and for the calls on eight keys come from all thirteen servers. Whole ECDH calls in assembly are timed on Granite Rapids, Ice Lake, Cascade Lake and Neoverse V2 and N1 (limits of 5.3 to 210). The inversions are timed on these cores and on Zen 5 and Zen 4, and calls with a busy sibling thread (switch busy, 48 rows) are timed on the first three.
- The M2 and M4 run on their performance cores, each as the sole guest on its machine, with a counter of 24 MHz.

</details>

### The Go implementation

Eight of the 737 rows of [go.csv](results/go.csv) [differ](#confirmed-differences), all of them inversions timed in isolation, on Zen 5 and Neoverse V2. The finer test, which ran only on the servers, flags six of 595 series, all of them inversions on Zen 5. Fifteen rows of ECDH are noisy, and no claim is made about them; nine are of ecdh_peer, in which each input has the stored tables of another peer. Among the passes, 199 lack the limit for late calls or for a scatter, and 121 of these are ECDH on random points. Compiled Go does not obey chapter 13's rules on loads. [Its README](../../go/README.md#secrets) describes how the Go implementation handles each effect.

The table gives the limits for signing / key generation / ECDH over both curves. ECDH is timed [from the pin on](#sampling), that is, from the moment the goroutine is [pinned](../../go/README.md#pinning-the-goroutine) to work on the key. The first column takes in both build levels (the default and x86-64-v3) and every backend in assembly that ran. An operation that ran twice in one build counts with its smaller limit. On the M4, ECDH runs only at a fixed point. Go has no rows on the M2.

| | assembly | selected backend, default level, SSBD by `AroundSecrets` | portable backend |
|---|---|---|---|
| Granite Rapids | 7.6 to 27 / 5.5 to 14 / 15 to 54 | 15 to 20 / 8.8 to 15 / 9.8 to 41 | 58 to 140 / 120 to 210 / 240 to 720 |
| Emerald Rapids | 4.7 to 12 / 4.2 to 8 / 4.2 to 17 | 4.6 to 8.7 / 4.2 to 5.9 / 5.1 to 12 | 25 to 40 / 21 to 30 / 110 to 130 |
| Sapphire Rapids | 7.1 to 25 / 5.4 to 16 / 17 to 57 | 7.3 to 21 / 5.2 to 10 / 9.7 to 22 | 24 to 42 / 19 to 42 / 110 to 130 |
| Ice Lake | 9.8 to 44 / 9.3 to 17 / 14 to 180 | 11 to 29 / 9 to 23 / 16 to 77 | 49 to 120 / 54 to 59 / 130 to 480 |
| Cascade Lake | 20 to 38 / 17 to 32 / 47 to 120 | 22 to 42 / 21 to 39 / 53 to 74 |  |
| Zen 5 | 3 to 9.9 / 3.6 to 6.2 / 4.6 to 28 | 4.2 to 8 / 5.5 to 7.1 / 5.4 to 14 | 16 to 34 / 13 to 26 / 49 to 110 |
| Zen 4 | 3.2 to 6.8 / 2.8 to 5.5 / 6.1 to 15 | 3.8 to 6.2 / 3 to 5 / 5.4 to 16 |  |
| Zen 3 | 7.1 to 14 / 5.1 to 9.2 / 15 to 36 | 7.6 to 15 / 4.8 to 7.6 / 13 to 37 | 13 to 29 / 9.1 to 20 / 28 to 86 |
| Zen 2 | 15 to 41 / 11 to 28 / 32 to 110 |  |  |
| Neoverse V2 | 6.6 to 71 / 7.2 to 73 / 13 to 240 |  | 13 to 25 / 12 to 20 / not timed |
| Neoverse V1 | 6.5 to 40 / 6.4 to 39 / 9.7 to 52 |  | 12 to 17 / 9.1 to 15 / not timed |
| Neoverse N1 | 6.8 to 17 / 7.6 to 13 / 31 to 50 |  | 22 to 42 / 18 to 58 / not timed |
| Apple M4, performance cores | 3.3 to 5.2 / 2.7 to 4.6 / 4 to 11 |  |  |

Three other forms of ECDH are also timed. The whole call has limits of 16 to 760 cycles on twelve servers, and the 15 passes of ecdh_peer have limits of 140 to 450. With the stored tables of one peer, the limits in assembly are 2.4 to 33 cycles, and with SSBD set by `AroundSecrets` they are 2.5 to 38 cycles.

Another 83 rows are the [controls](#controls).

<details><summary>Builds, operations and hosts</summary>

- The code is built by Go 1.27.5 at the default level, and on the nine x86-64 cores it is also built for x86-64-v3. Except in [longer-signing.csv](results/longer-signing.csv), [same-bytes.csv](results/same-bytes.csv), [deterministic.csv](results/deterministic.csv) and the first eight rows of [deterministic-classes.csv](results/deterministic-classes.csv), the results for Go in this folder are for code without [`drainSlowly`](../../go/README.md#constant-time) (`make no-loops`), which only deterministic signing calls; in that code each drain of the nonce generator has one call and one test of a flag fewer.
- The servers are shared hosts. The exceptions, which have virtual machines that fill their hosts, are Zen 3, Zen 4, and further runs of the product modulo n on eight cores and of the inversions on Cascade Lake, Zen 3 and Neoverse V2. A noisy row that passed when repeated is left out.
- The sampler is go/ctgo, written in Go without cgo, and the operations are named in go/ct_export.go. Under the backend name words, P-521 runs the backend neon.
- The rows key_draw (GenerateKey) use neither the classes of comb.py nor the classes for recodings. The rows mul_base use both, and they run the selected backend without SSBD.

</details>

### Two clocks on Zen 5

In the C and Rust implementations and in Go, signing with IFMA on Zen 5 differs for nonces of a single bit when timed by the constant-rate counter, but counts of core cycles show no difference. The inversions behave in the same way when they are timed separately. That is consistent with a clock frequency that depends on the data. The cause is not identified here.

For signing, the classes are reduced to nonces of a single bit and random nonces, and this lowers the limits to 0.2 to 0.7 cycle. The inversions keep all their classes, and those of C are timed by [inverse.c](inverse.c). Core cycles are counted by RDPRU, in virtual machines on shared hosts. Sizes and limits are in cycles ([clocks-zen-5.csv](results/clocks-zen-5.csv)).

| timed | by the constant-rate counter | in core cycles |
|---|---|---|
| signing, C by gcc and Rust, two hosts | all 8 rows differ: nonces of a single bit are faster by 0.2 to 0.4 | all 8 pass, at limits of 0.24 to 0.34 |
| signing, Go, two hosts | 3 of 4 rows differ: faster by 0.3 to 0.7 | all 4 pass, at 0.43 to 0.68 |
| inversions of the shared assembly in ifma, avx2 and mulx | 11 of 12 rows differ: zero and some patterns are faster by 0.4 to 0.8 | all 12 pass, at 0.15 to 0.66 |
| inversions of the portable C | pass | pass; 0.85 to 1.5 over both clocks |
| Go's four inversions | all differ, by 0.3 to 1.1, and the finer test flags all (0.06 to 0.07) | all pass, at 0.27 to 0.30; the finer test flags none, at 0.04 |

For signing, the limits in core cycles are close to the differences that the other clock finds. Two more calls of Go on P-384 pass in runs of this length: signing with its own nonce, for keys of a single bit and random keys, in core cycles on both hosts (limits of 0.6 and 0.69), and ECDH with stored peer tables in the portable backend, with all classes and by both clocks (2.2 and 2.7; 3.3 with SSBD by AroundSecrets).

### Plain loads on Ice Lake

On Ice Lake the time of a [plain load](../../writeup/13-constant-time.md#avoiding-plain-loads), which is addressed by a base register and an offset, can depend on the word stored at that address. The control that reloads words in this way differs in every run on this core without SSBD, while its counterpart, which reloads them through an index register, passes ([controls](#controls)). The shared assembly has a rule against plain loads of secrets, but when that rule is removed, the test detects no difference at the limits below. `make no-index` builds a copy in which the 506 loads that have their base as an index become plain. Loads folded into other instructions, vector loads and loads with a separate index are left as they are. On one shared host, neither build differs in any of its 32 rows ([no-index.csv](results/no-index.csv)):

| timed | backends | limits in cycles, with the index | with plain loads |
|---|---|--:|--:|
| both inversions alone ([inverse.c](inverse.c)), both curves | mulx, avx2, ifma | 0.49 to 0.83 | 0.53 to 0.64 |
| key generation and signing, P-384, 40 processes | mulx, with and without routines | 0.88 to 1.8 | 0.75 to 1.8 |
| these and both forms of ECDH, both curves | the same | 2.9 to 69 | 2.6 to 60 |

The rule is therefore based on [the test loops](../uarch/README.md#stored-words-on-ice-lake) and the control. In whole calls the effect is consistent with [the differences of the portable code](#confirmed-differences) on this core. In that code the compiler chooses the loads.

## Data-dependent prefetchers

Some cores prefetch from the addresses they encounter in data they load. Hence a secret word treated as an address leaves a trace. In the one control timed after training, this shows as no more than a few cycles. We look for the trace directly, by counting page walks in test loops on Granite Rapids, by a pointer probe on Granite Rapids and on Emerald Rapids, and by a marked cache line on Apple's cores.

### Granite Rapids

Once trained, the prefetcher follows secret words in the backend mulx of the shared assembly, in the portable C and Rust and in the Go implementation, and, after a small share of calls, in the backend avx2. It follows none in ifma, the backend that the C and Rust implementations select on this core, with or without its [routines](../../code/small/MACHINE.md#routines). Without training, it follows some in the portable C and in the Go implementation, in mulx called from Rust at a few places in the stack, and in one run of the portable Rust. None of the runs under SSBD shows this, but not every setting was run under it.

Other code on a core can train the prefetcher so that, for a load at a given code offset, it takes the words that the load reads to be addresses. Each word treated as an address must be translated, so a count of page walks that depends on the class of a secret means that the prefetcher has read it; but a walk that every secret causes, each at a different address, does not show up this way. [count.c](count.c) counts the walks during a call, and [sweep.sh](sweep.sh) repeats this count after training at each group of code offsets; its summary counts the groups with a difference of more than 0.1 walk per call and more than 5 standard errors, and prints the largest. Taking the count requires a whole machine. We have this count for the control below but not for the calls of the three implementations, which the [pointer probe](#the-pointer-probe) tests.

#### What triggers the prefetcher

The control *stride* makes the effect plain. One load, stepping by eight bytes, reads 43 words derived from the secret, four times over.

| setting | page walks per call | time |
|---|---|---|
| untrained | none | passes, at a limit of 0.06 cycle |
| trained | 22 for random secrets, 15 fewer for sparse ones | small secrets 1.2 of 7,570 cycles faster |
| trained, under any of Intel's three controls (SSBD, DDPD_U, DOITM) | none | passes, at limits of 0.17 to 0.28 |

The difference remains when predictive store forwarding is disabled (PSFD). The counts, in [trained-granite-rapids.csv](results/trained-granite-rapids.csv), and the times, in [whole-machines.csv](results/whole-machines.csv), come from a machine set up by [host.sh](host.sh), which pins the clock frequency and sets the processor controls.

The test loop [go/walks](go/walks/main.go) (`make walks && build/walks 114`; event 114 counts the prefetcher's page walks) varies the load and the word ([walks-granite-rapids.txt](results/walks-granite-rapids.txt)):

- *Loads.* Aligned eight-byte loads into a general-purpose register trigger the prefetcher, and no other load that we tried does so. It fetches the word 16 strides past the one loaded. It follows ascending strides of up to 2,048 bytes in almost every process, but follows strides of -128, -256, -2,048 and 4,096 only in some processes.
- *Words.* Under five-level paging, the prefetcher walks the page tables for those tried words whose top byte is 00 or ff, whether mapped or unmapped, and for no word below 32,768.
- *Walks.* Every process counts one walk for a mapped word. For an unmapped word, most processes count between 0.9 and 1.3 walks, and two of the nine processes count 3.3 to 4. Together, the walks for an unmapped word take 21–30 cycles, and up to 36 at the top of the address space. Where a process counts fewer than two walks, a word that differs from the preceding one only above bit 31 triggers no walk.

#### The pointer probe

A *pointer probe* needs no counter ([aim.c](aim.c), ctgo -aim, [aim.py](aim.py)). It picks the key or the nonce so that the words of one number in the call are addresses of lines that belong to the probe. It flushes those lines and, once the call returns, times a load from each. It can aim at the bytes as the caller passes them (in C and Rust), d, d/2, d·R, k, k/2, R/k, e + r·d (R being the Montgomery factor, 2^384 or 2^576) and the number whose bits are the signs of the comb or of a routine's digits. It does not aim at r·d or at the words of field elements.

A *run* aims at one of these forms in one link of the program. If there is training, the run trains at one group of 16 code offsets. It is scored as *followed* when a line is found in the cache after more than 1% of 1,000 calls, or, with training, after more than a quarter of 16 calls. *Longer* runs with training have 128 calls (a few have 400) and are scored as followed when a line is found after more than 2% of them. In a *sweep*, which has no training, the stack moves through 1 MiB in steps of 32 bytes, and a run is scored when a line is found after two or more of the four calls made at one position.

There are two controls. The first is a single load placed 16 words before a word that is the address of one of the probe's lines. With training, this load is followed in 19 of 64 processes (in 25 in longer runs, and in 7 on the host of Go's trained runs), so a single process can miss a load. Without training, or with SSBD enabled (not run on Go's hosts), it is followed in none of 64. The second runs each call, outside the sweeps, with random secrets, which are never scored as followed.

The table covers computing the public key of a given scalar, signing (in Go, both with a given nonce and with a nonce of its own) and both forms of ECDH, on both curves. For the shared assembly, it also covers the further calls for eight keys and for eight signatures, aimed at the first of the eight. A *kind* of call is a call in one build. Go's cells give the default build and then the build for x86-64-v3. C and Rust run in a virtual machine that has whole cores; Go runs in another such machine with training and on a shared host without ([aim-granite-rapids.csv](results/aim-granite-rapids.csv), sums in [counts.txt](results/counts.txt)).

| code | runs followed without training | kinds of call with a run followed after training | under SSBD |
|---|---|---|---|
| C and Rust, ifma | none of 6,528; in sweeps none of 408 | none of 72 (1,114,112 runs); in longer runs none of 72 (255,360 runs) | none after training |
| C and Rust, mulx | none of 6,528; none of 204 | 22 of 36, at strides of 8, -8, 16 and -16, on P-384 only at 16; in longer runs 22 of 24, also at -32, -48 and -64 | the same |
| C and Rust, avx2 | none of 6,528; none of 204 | none of 36; in longer runs 15 of 24, at -48 and once -96, after at most 5.5% of calls | the same |
| portable C by gcc; portable Rust | 12 and 0 of 1,344, in at most 4.9% of calls; 11 and 1 of 42 in sweeps | 8 of 8 each | the same |
| Go, ifma | 16 and 4 of 9,792, in at most 21% of calls; all in signing | 8 and 5 of 10 | none, with SSBD set through AroundSecrets |
| Go, avx2 | 5 and 9 of 9,792, in at most 16% of calls; the same | 4 and 2 of 10 | the same |
| Go, portable | 4 and 1 of 9,792, in at most 4.1% of calls; the same | 4 and 4 of 10 | the same |

The untrained result varies with where the code sits, as two loads whose code addresses share their low ten bits can form a stride together. This is why `make check-gen` in code/small pins down the text of the x86-64 assembly. In Go the largest shares without training come from one link, on both cores, in signing with a given nonce. In another link, of the build for x86-64-v3, that nonce is followed after training at most groups of offsets and at every stride. The loads responsible are not traced.

Runs of 16 calls miss words that are followed after a small share of calls. The [longer runs](results/aim-longer-granite-rapids.csv) score avx2 on both curves, from C and from Rust, and they score mulx at three more strides, with shares of at most 7%. At a few other strides, a line appears after one or two calls of 128. The loads are not traced. A load does not need a stride of its own: a single load in place of the trained one would reach the word 16 strides away, which at a stride of -48 is 768 bytes below it. The longer runs never find a line in ifma, whether for random secrets or under SSBD.

Four calls at a place can miss a word that is followed in a small share of them, so deeper sweeps make more calls at each place ([aim-places-granite-rapids.csv](results/aim-places-granite-rapids.csv)). They find one exception in the shared assembly, with mulx called from Rust on P-521. In two of eight links, a word of k/2 in signing or of d/2 in ECDH with stored peer tables is followed at one place in each process, after 3 to 17% of calls; two more processes of signing show a line after three and four calls, below the score. The cause is not traced. C runs these sweeps in one link by each compiler, and ifma with 20 to 24 calls only, so the sweeps do not show that the exception is peculiar to Rust or to mulx.

| deeper sweep | processes with a run followed |
|---|---|
| mulx from Rust, eight links, a range of 5 KiB, about 215 calls at each place, scored at over 2% | P-521: 3 of 80 in signing, 2 of 80 in ECDH with stored peer tables, none of 80 in key generation, none of 96 under SSBD; P-384: none of 160 in key generation and signing |
| mulx, key generation and signing on P-521, one link by gcc, one by clang and two of the eight from Rust (not the two above), two ranges of 20 KiB, one of them around that range, about 205 calls | none of 72 from C, none of 72 from Rust |
| the same calls, a quarter of all places in each process, 20 to 24 calls, scored at three | none of 160 in mulx, none of 48 in avx2 |
| ifma as detected, swept in the same way, the four main calls on both curves | none of 456 |

Under SSBD the portable code runs in another 32 processes for each pair of call and stride (344,064 runs in each language), and none is scored. However, for 5 of the 32 pairs of call and stride in the portable Rust, and for none in the portable C, a line is found after one of the 16 calls of some run. In four of them, the bytes of the key name the line, and in one, d·R names it. One run of signing from C, in ifma without routines and without SSBD, also shows a line named by the bytes of the key. An indirect call or jump mispredicted into the training code, which loads a word through the first argument and follows it, would leave such a trace. That is speculation across calls, which SSBD does not address and [our claims exclude](../../writeup/13-constant-time.md#assumptions-about-instruction-timing). No such branch is traced; [check-steps](../../code/small/CHECKS.md#rules-of-check-steps) and check-rust-steps refuse an indirect call or jump with a key as first argument inside a call, but they do not step the probe's adapter around the call.

<details><summary>Links and strides</summary>

- *C and Rust, untrained.* The runs have 32 links by each compiler, padded in steps of 32 bytes (EVEN=1), and the sweeps have one.
- *C and Rust, trained.* The assembly is trained at eight strides from -128 to 2,048 bytes, in eight links by gcc and in four links each by clang and by rustc. Under SSBD it is trained at 8, -8, 16 and -16 in half of these links. The portable code is trained at the same four strides in two links, with and without SSBD.
- *C and Rust, longer runs.* One link by each compiler. mulx and avx2 run the four main calls at 13 strides from -256 to 2,048 bytes, and under SSBD they run three of these calls at -48, -56, -64 and -96. ifma as detected runs the four calls at these 13 strides and at -24, -40 and -56. Its further calls, and all six calls without routines, run at seven strides from -24 to -128. Signing is also run at -128 with 400 calls in mulx, avx2 and ifma as detected, in four links by each compiler and under SSBD in one. None of these runs is scored. Without SSBD, a line shows in mulx after at most 1.8% of calls, and in avx2 after at most 1.3%.
- ifma runs as detected. In sweeps and after training it also runs without routines.
- *Go.* Calls are aimed only at forms that they contain, and the links vary the order and alignment of functions. The untrained runs have 144 links and were run twice. Training uses eight links. With IFMA it is done at 20 strides up to 2,048 bytes, and otherwise at 8, -8, 16 and -16.
- No call is timed after training.

</details>

### Emerald Rapids

This core shows a prefetcher with the same trigger, and in these runs SSBD stops it. All come from hosts that offer no counter, so page walks are not counted. DDPD_U and DOITM are not tried, and no call other than the control is timed after training.

The control *stride* passes untrained, at a limit of 0.05 cycle. After training, small secrets are up to 4.4 of 7,490 cycles faster (1.6 when repeated), and under SSBD it passes, at a limit of 0.28 ([whole-machines.csv](results/whole-machines.csv)). In go/walks (event 0, without a counter), the loads that set the prefetcher off and the distance of 16 strides, in one process, and the longer strides followed, in 41, are those of Granite Rapids ([walks-emerald-rapids.txt](results/walks-emerald-rapids.txt)). One test differs: a word that points to another page in every trial is scored as fetched (a timed load under 150 ticks) in the one process scored on the bare-metal Granite Rapids and in none of the 41 here. We do not know whether the core or the virtual machine causes this.

The [pointer probe](#the-pointer-probe) runs with the same forms, links and strides ([aim-emerald-rapids.csv](results/aim-emerald-rapids.csv), [longer runs](results/aim-longer-emerald-rapids.csv), sums in [counts.txt](results/counts.txt)). Its control is followed in 24 of 64 processes with training (25 in longer runs, 50 on the host of Go's trained runs), and in none without training or under SSBD (not run on Go's hosts). Random secrets are never scored as followed. The deeper sweeps and the additional processes of portable code under SSBD are not run here.

| code | runs followed without training | kinds of call with a run followed after training | under SSBD |
|---|---|---|---|
| C and Rust, ifma | none of 6,528; in sweeps none of 408 | none of 72 (1,114,112 runs); in longer runs none of 72 (255,360 runs) | none after training |
| C and Rust, mulx | none of 6,528; none of 204 | 30 of 36, at strides of 8, -8, 16 and -16 (on P-384 only at 16); in longer runs, 21 of 24, also at -32, -48, -64 and -128 | the same |
| C and Rust, avx2 | none of 6,528; none of 204 | none of 36, but in signing at -128 a line shows after up to 3 of 16 calls; in longer runs, 16 of 24, at -48 and once at -96, after at most 3.9% of calls | the same |
| portable C by gcc; portable Rust | 19 and 0 of 1,344, in at most 4.5% of calls; in sweeps 11 and 0 of 42 | 8 of 8 each | the same |
| Go, ifma | 12 and 4 of 9,792, in at most 14% of calls; all in signing with a given nonce | 7 and 5 of 10 | none, with SSBD set through AroundSecrets |
| Go, avx2 | 6 and 0 of 9,792, 2 in over 20% of calls, at most 36%; the same | 3 and 3 of 10 | the same |
| Go, portable | 4 and 0 of 9,792, in at most 8.5% of calls; the same | 4 and 3 of 10 | the same |

On one Sapphire Rapids host, in a virtual machine that takes up the whole host, the probe's control is followed in none of 64 trained processes, and go/walks, in 40, finds the line after at most 2% of the trials of any setting ([aim-sapphire-rapids.csv](results/aim-sapphire-rapids.csv), [walks-sapphire-rapids.txt](results/walks-sapphire-rapids.txt)). A guest cannot see whether its host has disabled a prefetcher.

### Apple M2 and M4

A probe that plays the peer in ECDH, and evicts and times cache lines around the call, tells apart two kinds of key when it knows the seed that scales the tables built from the peer's point, and not when the seed is fresh. With a known seed, DIT stops it on the M4 but not on the M2. It covers ECDH, in C and Rust on these two cores and in Go on the M4, and one test covers Go's public keys. It does not time calls but counts fetches of a single cache line; the times of calls on these cores are tested [by class](#results).

In ECDH, [marked.c](marked.c) plays the peer. It keeps drawing points until a word on the stack or in the work area (the scratch memory of the call) has the form of an address for some keys and not for others, and it then maps a *marked* cache line at that address. While the call runs, it evicts from the core's cache the line that holds the word. After the call it times a load of the marked line. If the load is fast, the prefetcher dereferenced the word. The probe touches only the lines it owns and recovers no key.

The C, Rust and Go implementations randomize the scale of the peer's tables, which keeps a peer that cannot predict the seed from giving a key-dependent word the form of an address. Each curve is probed in two ways, with a seed the probe knows and with a fresh seed per call (in Go with stored peer tables, per peer). For the C and Rust implementations, the probe covers ECDH without stored peer tables, in C and Rust with the assembly that these cores select (on the M4, a routine for P-384) and in the portable code of both; for Go, it covers ECDH with and without stored peer tables, on the M4 only (make marked, marked-go). Go's counts come from the same code as [its timing rows on that core](#the-go-implementation). A cell gives the number of calls after which the line was in the cache, first for a key that produces the word and then for a key that does not. The code runs in virtual machines ([marked-apple.txt](results/marked-apple.txt), sums in [counts.txt](results/counts.txt)).

| core | DIT | C and Rust, seed known | fresh seed | Go, seed known | fresh seed |
|---|---|---|---|---|---|
| M2 | set | 4,186 of 9,392, 0 of 9,538 | 4 of 9,754, 4 of 9,437 | not probed | not probed |
| M4 | clear | 2,248 of 17,790, 14 of 17,798 | 9 of 17,658, 10 of 18,241 | 134 of 1,576, 26 of 1,607 | 0 of 1,583, 0 of 1,623 |
| M4 | set | 1 of 18,042, 0 of 17,902 | 0 of 17,712, 1 of 17,895 | 0 of 1,564, 0 of 1,628 | 0 of 1,657, 0 of 1,562 |

With a fresh seed on the M2, the counts are 1 of 3,803 and 0 of 3,624 calls in assembly and 3 of 5,951 and 4 of 5,813 in portable code. The test is weakest in assembly on P-384, where the probe finds few words to aim at: with a known seed the line is fetched after 28 of 456 calls, and with a fresh one it is fetched after none of 598. On the M4 with DIT clear, one run of the portable C on P-521 accounts for all the fetches for keys without the word and for eight of the nine under a fresh seed. With a known seed, Go's fetches for the second kind of key all come from P-521 without stored tables, where six and seven of the 16 chosen words of its two runs are also stored while the table is built.

Go's public calls set DIT, so for the row with the bit clear, the probe calls their multiplication directly. The generator of marked.c has a fixed start: on the M4 the three runs of P-384 in assembly from C share their words, the three from Rust share most of theirs, and other runs share a few at most.

Another run, in Go on P-521, targets a word that holds four digits of the key, in ECDH with stored peer tables and in computing the public key. With DIT clear on the M4, the line is fetched after 0 of 819 calls, while in a build without the [tag bit](../../writeup/13-constant-time.md#apple-m2) (bit 15, which is set in stored digits so that they do not pass for an address) it is fetched after 67 of 787; with DIT set it is fetched after none in either build (marked-go d, marked-go-unmarked d).

## Loaded words as addresses (Zen 3 and Zen 4)

The time of a call on Zen 3 and Zen 4, and on Zen 5 mainly without SSBD, can vary with a secret word that the call never uses as an address. The effect appears with ordinary random secrets, so the test is the finer one, run in *long series* of 84 or more processes for C and Rust and of 24 or more for Go ([many.sh](many.sh)). We have not settled the cause; the mechanism that we infer is described in [chapter 13](../../writeup/13-constant-time.md#loaded-words-on-zen-3-and-zen-4). How large the effect is, and its sign, depend on where code and stack are placed.

The remedies for Ice Lake do not remove it on Zen 3 and Zen 4: it occurs with SSBD enabled, and in assembly that reads its secrets through indexed loads. It disappears in our series under a coding rule: no word loaded into a general register or the flags reaches an address or a conditional jump unless an lfence lies between them. A reload of a pointer or counter through a vector register also passes if the load is 64 bits wide; nothing is claimed for wider loads. The rule is enough in these runs, but it has not been shown to be necessary. The exceptions to the rule, its theorems and the checks on assembly are in [chapter 13](../../writeup/13-constant-time.md#the-rule-on-loaded-words). The runs do not set up the cache collisions on which [the other form of the effect](../../../000004-fast-frodokem/tools/reload/README.md#timing-of-single-loads) depends.

### The shared assembly with and without the rule

With the rule, none of 64 long series of key generation and signing in the shared assembly differs on Zen 3, Zen 4 and Zen 5. Without it, 41 of the 50 series that run bytecode programs differ, and none of the 16 series that run a routine for [k]G differs. `make no-rule` builds a copy of the x86-64 assembly in which the 176 reloads of addresses, counts, bytecode instructions and saved registers through a vector register become plain `mov`. Nothing else changes: secrets are still read by indexed loads, and the [64 zero stores](#long-series) stay. Both builds ran alternately on shared hosts, called from C and from Rust, on both curves, with times measured in core cycles ([no-rule.csv](results/no-rule.csv), [counts.txt](results/counts.txt)). On Zen 4 and Zen 5, the curve that has a routine for [k]G was also run without that routine (backend *plain*).

| core, backend | calls | series that differ without the rule | the same under SSBD | with the rule, both settings |
|---|---|---|---|---|
| Zen 3, avx2 | key generation and signing | 7 of 8, by up to 7.3 cycles | 7 of 8, by 0.23 to 2.2 | 0 of 16, at limits of 0.20 to 0.38 |
| Zen 4, ifma | the same, by programs | 8 of 8, by 0.14 to 1.5 | 8 of 8, by 0.16 to 1.1 | 0 of 16, at 0.05 to 0.12 |
| | by the routine (P-384) | 0 of 4, at 0.06 to 0.08 | 0 of 4, at 0.06 to 0.07 | 0 of 8, at 0.06 to 0.08 |
| | ECDH with stored peer tables, from C | 0 of 2, at 0.06 and 0.11 | 0 of 2, at 0.07 and 0.11 | 0 of 4, at 0.06 to 0.11 |
| Zen 5, ifma | key generation and signing, by programs | 10 of 10 on four hosts, by 4.3 to 12 | 1 of 8, by 0.14 | 0 of 16, at 0.05 to 0.07 |
| | by the routine (P-521) | 0 of 4, at 0.17 to 0.19 | 0 of 4, at 0.14 to 0.19 | 0 of 8, at 0.05 to 0.08 |
| | ECDH with stored peer tables, from C | 2 of 2, by 5.0 and 6.7 | 0 of 2, at 0.06 and 0.08 | 0 of 4, at 0.04 to 0.06 |

Three of the fourteen series that differ on Zen 3 are below their limits, and the sum of squares flags them: their differences change sign among processes. On Zen 3, ECDH on P-521 through the routine differs in neither build, at limits of 3.7 to 6. These runs thus do not test the rule on the routines.

The script [follow.py](follow.py) looks for the word. It times a call on 1,024 random inputs and, with [stores.c](stores.c), records every word that the call stores on the stack or in the work area; it then tests the low six bits of each such word, and of each input byte, against the mean times ([follow.txt](results/follow.txt)). On Zen 5 the time tracks the lowest bit of the words in which the program stores four digits of the comb. That bit is the sign of a digit, which is one bit of the recoded key or nonce. In two of the four series the time also tracks a byte of the key itself. In signing on P-384 called from C, six such words each shift the time by 1.8 to 6.2 cycles on average, and by up to 16 in single processes; together they explain nearly all of the difference. In three series on Zen 4, no word shifts the mean, at limits of 0.2 to 0.7 cycle for a single word; in one of these series the sum of squares flags words whose mean effect is under 0.2.

### Long series

Random inputs show no difference in any long series of key generation and signing for the shared assembly. The portable C and Rust differ on Zen 3 and Zen 4, mostly under SSBD, and Go differs in three series on Zen 3 and in a few of signing with no random bytes or the same ones on Zen 4. The table does not include the series [above](#the-shared-assembly-with-and-without-the-rule), nor those of Go's signing in longer processes, with the same random bytes or with none, which follow it. Sizes and limits are in cycles ([stale.csv](results/stale.csv)).

| code, cores | what differs | limits |
|---|---|---|
| shared assembly, avx2, Zen 2 and Zen 3 | none of 16 series each | 0.17 to 0.23 on Zen 2, 0.21 to 0.32 on Zen 3 |
| shared assembly, mulx, Zen 2 | none of eight series | 0.14 to 0.41 |
| shared assembly with IFMA, four Intel cores | none of 64 series | see below |
| portable C and Rust, Zen 3 and Zen 4, under SSBD | ten of 16 calls, each run on two hosts: C on Zen 4 with P-384, by 1.8 to 2.4; Rust on Zen 3 with both curves and on Zen 4 with P-521, by 1.2 to 3.4 (on Zen 3, one of three series of signing on P-521 passes, at a limit of 3); on one of the two hosts, C on Zen 3 in key generation on P-384, by 0.8, and in signing on P-521, by 1.4 | 0.3 to 3 with and without SSBD |
| the same without SSBD | one of 16 calls: on one of two hosts, key generation on P-384 in C on Zen 4, by 0.4 | |
| portable C and Rust, Zen 5 | none of 16 | 0.17 to 0.66 |
| Go, twelve servers | three of 250 series, all on Zen 3 without SSBD: ECDH with stored peer tables on P-521 in AVX2, by 1.0, and key generation and signing on P-384 in the portable backend, by 0.8 | with IFMA 0.07 to 0.26 on Zen 4 and 0.12 to 0.64 on Zen 5; with AVX2 0.23 to 0.66 on Zen 3; 0.4 to 11 elsewhere |

For the calls that run a routine for [k]G on the Intel cores, the limits are 0.10 to 0.18 on Ice Lake with P-384, 0.09 to 0.25 on Sapphire Rapids with both curves, 0.17 to 0.29 on Emerald Rapids with P-521 and 0.05 to 0.09 on Granite Rapids with P-384.

*Go.* The series cover key generation, signing and ECDH with stored peer tables, on x86-64 both in the default build and in a build for x86-64-v3. The ECDH on Zen 3 differs in the default build only. Among these series with IFMA on Zen 4, the estimate nearest to a difference is 0.11, at 4.0 standard errors, short of the 4.5 that count as a difference; it is in signing on P-521 with SSBD for the whole process. With SSBD by AroundSecrets, the two calls of the portable backend on Zen 3 pass, with estimates of 0.6 at limits of 0.66 and 0.75. That backend passes on Zen 4, at limits of 0.73 to 3.6. In signing, each input has random bytes of its own, which are the same in all its calls. Six further series of signing on P-384 with IFMA on Zen 4 have longer processes, of 90 seconds each ([longer-signing.csv](results/longer-signing.csv)). None differs over all processes (limits of about 0.12; the nearest at 4.0 standard errors). Under the hook, 1 of 208 processes varies, by 2.9, and nine follow a byte, by 1.4 to 3; without SSBD, 5 of 104 processes vary, by up to 2.3, and five follow a byte, by 1.8 to 5.2. The median limits for single processes are 1.1 and 1.2, and chance gives less than 0.1 processes that follow a byte in each setting. Beside these six ran six series of the build without `drainSlowly` (`make no-loops`, [longer-signing-no-loops.csv](results/longer-signing-no-loops.csv)): none differs; under the hook 6 of 208 processes vary, by up to 3.2, and ten follow a byte, by up to 9.5; without SSBD 6 of 104 vary, by up to 2.7, and seven follow a byte, by up to 6.2.

*The same random bytes in Go.* Further series on Zen 4 give all inputs the same random bytes (`FIXED=2`, [same-bytes.csv](results/same-bytes.csv)). Twelve series, on P-384, have longer processes, with median limits of 1.1 and 1.2. Without SSBD, one of four series differs over all processes, by 0.12, at a limit of about 0.12; 9 of 208 processes vary, by up to 3.3, and 14 follow a byte, by up to 10. Under the hook, none of eight series differs over all processes, at a limit of about 0.12; 2 of 416 processes vary, by up to 1.6, and eleven follow a byte, by up to 4.9. Chance gives 0.2 processes that follow a byte in the two settings together. The pooled halves share more than their limit in four of the series without SSBD and in one under the hook. The build without `drainSlowly` (`make no-loops`, [same-bytes-no-loops.csv](results/same-bytes-no-loops.csv)) ran beside six of these series: one of its six series differs (under the hook, by 0.02, at 4.8 standard errors and a limit of 0.13), 6 of 312 processes vary, by up to 4.6, and seven follow a byte; with the loops one series differs (without SSBD), four processes vary and nine follow a byte. The file's other twelve series, on another host, do not differ.

*Deterministic signing in Go.* The operation sign_nil signs without a random source and stops before the encoding in DER, whose length depends on the public signature. It is timed with IFMA on Zen 4 in fourteen long series ([deterministic.csv](results/deterministic.csv)). Without SSBD, two of the five series on P-384 differ over all processes, by 0.09 and 0.11 at a limit of 0.10 (4.6 and 4.7 standard errors); the other three pass at 0.12 and 0.13, and the two on P-521 at 0.19 and 0.23. Of the 1,716 processes, three vary, by up to 1.4, and five follow a byte, by 1.2 to 6.5 (chance gives 0.5); the three that vary and four of those that follow a byte are on P-384, and in one series the pooled halves share 0.41, at a limit of 0.40. With SSBD by AroundSecrets, none of the seven series differs, at limits of 0.10 to 0.21, none of 1,716 processes varies, and one follows a byte, by 1.6 (chance gives 0.5). Only the six longer series, with 312 of the 3,432 processes, have median limits below 3. The test by classes passes, at limits of 3.6 to 7, and in the same runs sign_nil takes 12% to 16% more cycles than sign, whose random source here only copies bytes ([deterministic-classes.csv](results/deterministic-classes.csv)). In a build without `drainSlowly` (`make no-loops`), it takes 1% to 2% more without SSBD. None of that build's six series, all on P-384 and on the same host, differs over all processes, at limits of 0.11 and 0.12 (the nearest at 4.3 standard errors, without SSBD), and one of 832 processes follows a byte, by 3.9, under the hook; in three of its four longer series the pooled halves share 0.34 to 0.41, at limits of 0.33 to 0.35 ([deterministic-no-loops.csv](results/deterministic-no-loops.csv)). Of the longer processes on P-384, 4 of 104 vary under the hook, by up to 2, where none of 104 does with the loops; without SSBD none of 104 varies, where 3 of 104 do with the loops. These counts are too small to tell the two builds apart.

*The 64 zero stores.* Every call of the C and Rust implementations on x86-64 that works on a key or nonce starts with 64 zero stores (in C, in builds with the assembly). These are meant to push the caller's copy of a key out of the store queue. Within a series, the count of stores between copying the input and making the call is varied across processes (sample -z). When the build leaves out the 64 stores (`make no-drain`), none of the 16 series on each of Zen 2, Zen 3 and Zen 4 differs, at limits of 0.20 to 0.66 on Zen 2, 0.22 to 0.35 on Zen 3 and 0.06 to 0.11 on Zen 4. These runs therefore give no evidence that the stores matter.

*Processes that follow a byte.* [stale.py](stale.py) counts the processes whose timing follows the low six bits of an input byte in one direction: slower for values at which an access at that byte, read as an address, would be unaligned or cross a line. Without the rule on loaded words, it finds 1,073 of the 1,084 processes in the twelve series that differ on Zen 5 without SSBD. For unchanged builds its count is close to what chance would give ([counts.txt](results/counts.txt)), in the series of C and Rust as well as in those of Go, with one exception: signing in Go with IFMA on Zen 4 without SSBD, which has all eight processes in the first cell of the table below. The longer processes of signing above are not in the table; some of them follow a byte under the hook too.

Both the byte that a process follows and values derived from the input can be secret, and stale.py does not test such derived values. The exception is the finished signature, which is public and is tested in both directions, in the longest series of signing. Each cell gives the processes that follow a byte, with the number expected by chance in brackets.

| Go with IFMA on Zen 4 | without SSBD | SSBD by AroundSecrets | SSBD for the whole process (signing only) | largest difference |
|---|--:|--:|--:|--:|
| a byte of the input ([stale.csv](results/stale.csv)) | 8 of 4,592 (1.6) | 1 of 3,968 (1.3) | 0 of 1,248 (0.6) | 6.5 |
| a byte of the signature ([stale-signature.txt](results/stale-signature.txt)) | 0 of 1,248 (0.8) | 6 of 1,248 (0.8) | 2 of 1,248 (0.8) | 5.7 |

### The first word of a key in Go

Go checks a pointer for nil by a load through it, so the Go implementation's private key begins with a pointer and not with the scalar. `make key-first` swaps the two. In the swapped build for x86-64-v3, with IFMA on Zen 4, ECDH with stored peer tables on P-384 differs among random keys by 0.21 and 0.12 cycle on two hosts, and by 0.15 and 0.12 with SSBD by AroundSecrets, at limits of 0.07 to 0.09. In 12 of the 864 processes, the time follows a byte of the key, with differences of up to 10 cycles. All four series pass in the build with the pointer first, at limits of 0.07 to 0.10 (rows *key first* and *unchanged* of [stale.csv](results/stale.csv)). The mechanism is not established.

### Single processes

The finer test looks for differences that recur from process to process. Inputs can also differ in a way that is particular to one process, with its placement of code, stack and heap. In the shared assembly no process varies in this way. A few processes vary in this way in Go with IFMA on Zen 4, in Go with AVX2 on Zen 3 and in the portable C and Rust. More processes vary, by as much as 15 cycles, in Go's portable backend of P-384 on Zen 3 without SSBD.

[within.py](within.py) compares the mean times of the inputs in two halves of a process's calls: a process *varies* if they are correlated at over 4.5 standard errors, and its size is the r.m.s. difference that the halves share. A size at a process's limit is seen half of the time; the table gives the limit of the median process of each series. The series are the ones above, apart from Go's signing in longer processes, with the same random bytes or with none; for Go, they cover up to 32 links ([within.csv](results/within.csv)).

| code, core | SSBD | processes that vary | size, cycles | limit |
|---|---|--:|--:|--:|
| shared assembly, ifma, Zen 4 | with and without | 0 of 3,136 | | 0.8 to 1.8 |
| shared assembly, ifma, Zen 5 | with and without | 0 of 2,534 | | 0.6 to 1 |
| shared assembly, avx2, Zen 3 (ECDH aside) | with and without | 0 of 4,032 | | 2.9 to 5.5 |
| shared assembly, Zen 2: avx2; mulx | with and without | 0 of 1,800; 0 of 720 | | 2.4 to 3; 1.8 to 5.2 |
| shared assembly, ifma, four Intel cores | with and without | 0 of 12,872 | | 1.4 to 18 |
| portable C, Zen 3 | none; SSBD | 11 of 896; 2 of 896 | 5.2 to 30 | 4.8 to 16 |
| portable C, Zen 4 | none; SSBD | 7 of 896; 19 of 1,120 | 5 to 29 | 5.2 to 9.6 |
| portable Rust, Zen 3 | none; SSBD | 5 of 896; 5 of 1,344 | 6.4 to 57 | 5.7 to 27, and 260 in one series |
| portable Rust, Zen 4 | none; SSBD | 4 of 896; 0 of 1,120 | 4.3 to 12 | 4.1 to 15 |
| portable C and Rust, Zen 5 | with and without | 0 of 1,448 | | 2.2 to 9 |
| Go, ifma, Zen 4, both builds | none; by AroundSecrets; whole process | 5 of 4,592; 0 of 3,968; 0 of 1,248 | 1.4 to 6.5 | 1.3 to 5.4 |
| Go, ifma, Zen 5, both builds | none; by AroundSecrets | 0 of 1,080; 0 of 1,080 | | 1.6 to 8.8 |
| Go, avx2, Zen 3, both builds | none; by AroundSecrets | 3 of 1,584, in ECDH on P-521; 0 of 1,584 | 4.3 to 6.8 | 3.6 to 10 |
| Go, portable backend, Zen 3 | none; by AroundSecrets | 31 of 816, all among the 576 on P-384; 0 of 816 | 6.3 to 15 | P-384: 7 to 10; 9.6 to 15. P-521: 32 to 37; 36 to 49 |

Other builds and runs fill in the picture:

- *Shared assembly without the rule on loaded words.* On Zen 4 and Zen 5, processes vary in every series that differs, and on Zen 5 without SSBD all of them vary. On Zen 4, 8 and 15 of 112 processes also vary in ECDH with stored peer tables on P-521, even though those series pass, and so do 3 of 896 with the routine for [k]G. On Zen 3, excluding ECDH, 271 of 1,792 processes vary, by as much as 73.
- *Shared assembly without the 64 zero stores.* None of 5,132 processes varies on Zen 2, Zen 3 and Zen 4, at limits of 2.5 to 120, 3.1 to 4.9 and 0.8 to 1.7.
- *Portable C and Rust.* Only one of the 53 processes that vary does not run P-384.
- *Go's portable backend on Zen 3.* Of the 31 processes, 26 are in ECDH with stored peer tables, which has the lowest limit and passes over all processes; five of them are among the ten processes of one link. When the processes of a series on P-384 without SSBD are pooled, the halves share 3.7 to 5.4 cycles, at limits of 1.6 to 2.3.
- *Go on the other cores, and in the portable backend on Zen 4.* No process varies, at limits of 3 to 120.

## Solved points

In ECDH the peer chooses the point and can tailor it to the key. If P = [1/M]S, then S appears in the computation of [k]P at the step where the accumulator is [M]P, and the top digits of k determine M. The attack is Goubin's refined power analysis, mounted through timing. Each of the two curves has points S that put a zero into the arithmetic: x = 0, where X vanishes, and x = -1, where the numerator 3x² − 3 of the tangent vanishes.

Such points are classes of ECDH on random points (ecdh_key, ecdh) in the [results](#results), and no flag is raised for them in any of these rows. [comb.py](comb.py) solves for x = 0 in the comb of the shared method: at a table entry, at the sum of a column, early and late in the chain, and at R + T for the accumulator R and the sum T of a column, a point that the [column step](../../writeup/04-variable-base.md#one-sign-per-base) R ← 2R + T does not form. [solved.py](solved.py) solves for both points in the chain of each routine for [k]P, following the routine's recoding of the scalar, and for windows of six bits it also solves for x = 0 at a table entry. Every class comes with a twin solved for another scalar, since an attacker would compare the two. When run as scripts, both files check in the group that the chosen point arises in ECDH without stored peer tables. It is not checked whether the limbs then hold a zero; redundant limbs can hold another multiple of p. Values that vanish only through a relation between two multiples of P, or that depend on Z, are not solved for. Stored peer tables are solved for only in Go (ecdh_peer), where nine of 24 rows are noisy.

## Taint tracking

Every secret-dependent branch that taint tracking reports in the C and Rust implementations, and in the Go implementation on x86-64, is on a rejection or a finished result, and taint tracking reports no address.

The tools mark the secrets and follow them through the executed instructions, reporting branches and addresses that depend on secrets, for any values along the executed paths. They do not measure time. Valgrind, used as in ctgrind [2], does not run AVX-512 or SVE, nor look at the time of instructions. It can also miss the address of a prefetch, or of a load whose value is not used. As released, it can lose a secret that passes through flags alone, such as the carry of `adcs` on AArch64, or that decides one of two branches to the same place, which it may join into one; the runs below use [a build with these gaps closed](../../code/small/CHECKS.md#valgrind-for-check-taint). Our [steptaint](steptaint/README.md) single-steps the program and covers every x86-64 backend, and it does report instructions that it lists as variable-time.

The C and Rust implementations include their own valgrind and single-stepping checks (`make check-taint`, `check-rust-taint`, `check-steps`, `check-rust-steps`, `check-trace`; described in [CHECKS.md](../../code/small/CHECKS.md)). The runs stored here extend the first two of these to more compilers and settings, and they follow the key, the nonce, the digest and the seed with tools that share no code with those checks. The calls covered are key generation, signing, ECDH, the building of stored peer tables, ECDH with such tables, and the further calls that handle secrets.

| tool | coverage |
|---|---|
| valgrind, x86-64 | 65 builds of the C implementation by gcc 9 to 14 and clang 14 to 20, in six settings each, covering the portable code, mulx, avx2 and their routines for Cascade Lake and Zen 2; the portable code of the Rust implementation, in six settings ([taint.txt](results/taint.txt)) |
| valgrind, AArch64 | 60 builds of the C implementation by gcc 9 to 14 and clang 15 to 20, covering the portable code, neon, words and the routines for Apple's M4; the portable and neon backends of the Rust implementation, in six settings ([taint-aarch64.txt](results/taint-aarch64.txt)) |
| steptaint | 1,134 operations in builds by gcc 13, clang 18 and rustc, for every backend, setting and set of routines ([small-x86.txt](steptaint/results/small-x86.txt)); the portable code of the C implementation in 65 builds for wider targets ([compilers.txt](steptaint/results/compilers.txt)) |

The runs report nothing beyond the branch on the status in Rust's key generation and signing. steptaint counts the bytes left tainted after a call without identifying them. Tables at the [random scale](../../writeup/04-variable-base.md#random-scale), which derives from the seed, stay in memory.

On AArch64 these runs omit the backend sve and the two routines for [k]P that only Neoverse cores select; Rust runs further omit the backend words and the other routines. In the omitted code, only `check-steps` and `check-rust-steps` follow secrets (for the building of stored peer tables they compare runs on three seeds instead), and both pass on Neoverse V2 in builds by gcc 13 and rustc ([commands.txt](../results/commands.txt)). No taint tracking runs on the Go implementation for arm64, which has [TestTraces and TestSteps](../../go/README.md#tests).

The value barriers of the portable C are a precaution that these compilers do not put to the test: with the barriers removed (`PART=no-barrier sh taint.sh`), valgrind reports none of 52 builds on x86-64 and none of 48 on AArch64 ([taint-no-barrier.txt](results/taint-no-barrier.txt)). The table scans of the portable C derive their masks from vector comparisons. [A scan with scalar masks](steptaint/README.md#value-barriers) is reported at some optimization levels of clang 16 to 20 unless each mask has a barrier.

[steptaint/small.sh](steptaint/small.sh) also traces 20 operations per curve of the Go implementation, for every backend on x86-64 and with the tag `purego`. Six branches depend on secrets, and the outcome of each is learned by the caller: key or nonce out of range, r or s zero, and a zero denominator (three places); key generation instead discards a draw out of range. A finished signature or public key counts as public. The inversions in x86-64 assembly pass a secret index to `bzhi`, as those of the shared assembly do; steptaint looks at this index and at shift counts in Go alone. NewPrivateKey and the signatures made by crypto/ecdsa are left untraced. A copy of the key, or of a nonce given as input, left in memory after any call but those that return or parse a key, fails the run; none is found. All 77 runs with an [injected leak](steptaint/seeded.py) report the leak, whether it was injected into the C and Rust implementations or into Go.

[scan](scan/README.md) inspects live Go processes once their calls return, 720 processes per build and backend ([scan-go.txt](results/scan-go.txt)). In builds without cgo, it detects no key, nonce or shared secret in ifma, avx2, sve2, neon or words. One process in sve2 matches four digits of a recoded key, and we attribute this match to chance. In builds that link cgo, 74 to 148 processes hold words of a secret, always on a signal stack, and at most 14 hold a complete one. With the `purego` tag, no process on x86-64 holds words of a secret; on two AArch64 cores 291 and 304 hold part or all of a secret in registers, and in memory 81 and 89 hold some words and another 31 and 3 a complete secret. Its README has the counts by build, and a test of what [a signal leaves](scan/README.md#signals-in-c-and-rust) in calls of the C and Rust implementations.

## Method

### Groups of inputs

Several processes time an operation, each pinned to one CPU and given a separate table of inputs. Inputs come in groups of eight. Sixteen *reference* groups are entirely random. In the other groups, one secret input comes from a *class*, for instance "short scalars", while the other inputs are random. One class is a fixed random value (dudect's fixed class); another is random and should never differ (the null class). Every process draws fresh random values. Keys and nonces are valid scalars, and points and digests are public.

<details><summary>The classes</summary>

- Values ([kinds.py](kinds.py)): 1, 2, 3, -1, -2, +-1/2, 1/3, single bits, runs of ones, sparse, dense and short values, lengths at the edges of bytes, limbs and words, zero halves, a cleared or set block, and repeated bytes, words and limbs. For the inversions in Go, the values include 0.
- Scalars for multiplications additionally include values that recodings map to equal digits: odd digits of 4 to 10 bits, runs of 4 to 20 equal bits (columns of combs), the same values offset by 1/2, and values near 0 and n.
- Scalars that the code under test maps to equal or opposite digits, or to the first, last or low entries of its tables: for the signed comb in the layout of the backend ([comb.py](comb.py)), and for each [routine](../../code/small/MACHINE.md#routines) in the recoding and layout of that routine ([routines.py](routines.py)), together with the [exceptional scalars](../../writeup/06-exceptions.md#the-last-addition) that a routine treats under a mask. [layout.c](layout.c) prints a backend's layout and the routines that it takes.
- Related inputs: key equal to nonce, s = 1 and [solved points](#solved-points).
- For calls that process eight keys or signatures ([classes.py](classes.py)): eight members of one class, eight equal values, opposite pairs, and one special value among random values.

</details>

### Sampling

The samplers ([sample.c](../../../../tools/ct/sample.c), [go/ctgo](go/ctgo/sample.go)) cannot treat the classes differently, as they have no information about them. Inputs are generated beforehand, drawn in random order and copied into one buffer by the same code. Calls are logged under random labels and not under the input's number in the table, since that number would reveal the class. The Go sampler logs the memory position of the input instead of a label, and that position changes as described next (the stored rows of its inversions on the unshared Neoverse V2 were logged under labels).

After every fourth pass over the table, the inputs are moved to new memory locations, filled in location order, so that the classes at the end of the table are not the freshest in the cache. Each of these precautions makes the code executed and the memory accessed before a call independent of the class.

Because predictors keep state from call to call, the preceding call matters. Calling each input twice gives three *histories*: a call after a different input (*other*), a call after the same input (*same*), and a call on a random input counted under the class of the preceding call (*next*). An effect may show in one history alone.

A virtual CPU can share its core with other work. The samplers can run a probe of a few hundred cycles before and after each call. The time of the probe doubles while the SMT sibling thread is active, and the *judge*, the program that computes the verdict, then evaluates *quiet* and *shared* calls separately. The test is run by [narrow.sh](narrow.sh), which omits this sorting and treats every call as quiet. Activity on a sibling thread is then reflected in the noise and, through the noise, in the limit.

Without stored peer tables, an ECDH call begins with work that does not read the key: it checks the point and, in the shared method, builds a table from it, which accounts for more than half of the call. The operations ecdh_key and ecdh_fixed_key exclude this step from the timed interval. For the C and Rust implementations, `make keyed` builds a copy that reads the clock immediately before the part of the call that loads the key, and the tables of a routine that computes [k]P fall inside that part. In Go the clock is read at the moment the goroutine is pinned (AroundSecrets).

Each build is linked eight times, every time with different padding and a different order of objects (of functions, in Go), and each process runs one of these *links*. On x86-64, half of the processes call with MXCSR = 0x1f80 and the other half call with 0x1fa0.

### Statistics

Clock drift is removed first: from each time, whatever its class, the median of its sixteen neighbours is subtracted. A secret can then *shift* all calls of a class, or it can make some of them *late*; an effect can delay a small share of the calls while the median stays where it was. A call counts as late when it lies more than four deviations (of the lower half) above the middle, and this rule is applied repeatedly until few further calls drop out. For every class, history and state of the core, the following four statistics are set against those of the reference calls:

- the median of the calls that are not late;
- the mean of their middle 90%;
- the proportion of late calls;
- the proportion below the 5% point of the reference.

Small differences common to many classes are picked up by a sum of squares over all classes. Since random secrets may also differ among themselves, two statistics look at single inputs through their clipped means in two halves of the calls. One is the *scatter*, the correlation, from one half to the other, of the times of the 128 inputs of the reference groups. The other is the input furthest out in both halves. For comparison with dudect, Welch's t on cropped raw times is printed, but it plays no part in the verdict. In the programs and result files, each of these statistics is named a figure.

### Decision rule

When time is independent of the input, each group behaves like a reference group. It follows that the differences among the sixteen reference groups give each process's standard error without any model of the noise. Processes are combined in a weighted mean, and in a sum of squares for effects whose sign changes with the placement of code and data. Each process contributes at most 4 of its standard errors (3 in the sum of squares) and weighs no more than the fourth steadiest. These caps prevent one process alone from raising a flag. The two statistics for single inputs are left uncapped, because the unusual input may occur in few processes.

An operation has 700 to 3,300 statistics, many of them correlated, and among so many some are large by chance. A statistic above 4.5 standard errors (p = 7e-6) is *flagged*. The operation is then sampled again in at least eight fresh processes, which use the same tables of inputs for as long as these suffice and new tables after that. The test is limited to the flagged statistics. If the statistic once more exceeds 3.5 standard errors with the same sign (p = 2e-4 per look), the flag *stands* and the difference is confirmed. The flag is *cleared* if the statistic is below 2.5 standard errors and the first estimate is excluded by 3 (for sums of squares, which have no sign, below 1.5 instead). In any other case the flag is *open*. [One judge](../../../../tools/ct/judge.py) applies this rule to C, Rust and Go.

### Detection limits

At the end of every timed interval comes a chain of dependent divisions, 1/1 or 9/3. The Intel cores take one cycle longer for the second, a difference that each process measures, and in this way the operands insert a delay without a branch. On cores where the two divisions take the same time, loads within or across cache lines take their place, and if those fail, integer divisions are used (in Go, only under the coarse counter of Apple's cores, where they come first).

Five more groups of random inputs receive delays of +1, +4, -16 and +64 steps, and of +64 steps in one call of sixteen. One step is a cycle, or roughly 1/20,000 of a long call, though on Neoverse it is at least five cycles. These groups show how each statistic responds to a delay of known size. A shift does not count toward that response if the rule for late calls removes it in a quarter or more of its calls. The call that sets the length of a step runs on a random input. In the stored rows of Go that were [logged under labels](#sampling), that call ran on any input of the table, in most cases on one of a special class. That can change the size of the delays but not the scale of the limits, since each process measures its step.

The detection limit is the delay that gets flagged nine times in ten: an expected z of 5.8. Reaching this limit takes 6.4 standard errors with eight equal processes, and more when few processes carry most of the weight ([simulate.py](../../../../tools/ct/simulate.py)). The limit is reported both as a shift of all calls, in cycles, and as a proportion of calls that are 64 steps late. Further rounds (ROUNDS) are added as long as the limit exceeds 0.05% of the call. A limit applies to a difference common to all members of a class. One unusual member among eight is diluted.

An operation *passes* when no flag stands or is open and the inserted shifts are detected, in quiet calls or, failing that, in shared ones. A pass can lack other limits, and its verdict then says so: "no late limit", "shared only" when it rests on shared calls, or "shift only" when there is none for a scatter, as in ECDH on random public points, whose times are not compared input by input. An operation *differs* when a flag stands, and is *open* when none stands and one is open. Without such flags, should the shifts go undetected, it is *noisy*, and no claim is made.

The *finer* test uses no classes; it only checks whether random inputs differ at all. A *series* consists of timings of 256 inputs, taken in one process per CPU under narrow.sh and in many more processes under many.sh. The statistic is the r.m.s. difference among the inputs that recurs from process to process. For this statistic the limit is the size that is flagged half of the time, and the threshold is again z = 4.5. For C and Rust, a flag is tried again in fresh processes on the same inputs, and stands above 3.5 or is cleared below 1.5.

In the finer test, calls that lie more than 60 cycles from the middle, or three deviations where that is more, are cut off as disturbed. An input that loses over half of its calls in this way counts as late by the width of the cut; one that loses fewer shows only in the two statistics for single inputs.

### Controls

The small functions in [controls.c](../../../../tools/ct/controls.c), and their counterparts in [Go](go/ctgo/controls.go), behave in known ways. narrow.sh times them under the names `control` and `go:control`. The branches, the large lookup and the function on registers (and in Go also the indexed reload) must behave as stated; otherwise the run of the controls writes its rows and ends with an error status, as for the exceptions in the Go column below. The reloads and *stride* are written for x86-64.

| control | expected result |
|---|---|
| a branch on one bit; a branch taken by one secret in 32; a lookup in a large table | detected |
| a function that works on registers only; a reload of stored words through an index register | passes |
| that reload done by plain addresses | detected on cores that show the effect described in [../uarch](../uarch/README.md) |
| *stride*, a load that steps evenly over secret words | detected under a [trained prefetcher](#data-dependent-prefetchers) |

The shared tools have [their own tests](../../../../tools/ct/README.md#the-timing-test). For the Go sampler, controls.py makes two checks: the finer test must flag the rare branch without excluding any process, and the length of a step must not change when all inputs other than the first return early.

The outcomes are in the table ([controls.csv](results/controls.csv); [go.csv](results/go.csv) for Go). When the reload through an index register differs although it should pass, it does so on hosts that nothing else uses. The differences recur in fresh processes, and their cause has not been traced.

| control | C | Go |
|---|---|---|
| branches, large lookup | always detected | always detected |
| function on registers | passes in all 42 rows | always passes |
| plain reload | differs on Ice Lake in all eight runs without SSBD (one of them with a busy sibling thread) and passes in both runs under SSBD; differs in two of seven runs on Zen 4 and one of seven on Zen 5, by up to 0.3 cycle over all classes and by 1.8 and 4.5 for one input | differs on Ice Lake, and by 0.4 for one class on Zen 5 |
| indexed reload | differs in two runs on Zen 4 and in three runs on Zen 5, by less than 0.1 cycle over all classes, by 0.65 for one class and by up to 2 for single inputs | always passes |

One more control is a lookup in a table that stays in the first-level cache. An observer of the cache can see it, but it barely leaks through the time the call takes. It passes in all 40 of its rows in controls.csv, but it is detected on an unshared Granite Rapids, at a limit of 0.008 cycle ([whole-machines.csv](results/whole-machines.csv)). The Go version of this control is detected on Ice Lake, where a single input is an outlier by 5 cycles, and on Neoverse V1, at limits of 0.28 and 0.04 ([go.csv](results/go.csv)).

## Usage

A library's operations are described by an *adapter*. The *sampler* times them, and the *judge* computes the verdict. For C and Rust, the sampler, its driver and the judge are the repository's [shared tools](../../../../tools/ct/README.md), and this directory has the adapter and the classes. Go has its own sampler, written in Go, and a driver for it; the judge is the same. The programs need Linux on x86-64 or AArch64 (the test by classes also runs under macOS), Python 3, NumPy and SciPy, gcc or clang, cargo, Go and perl. If the shared tools are in another folder, CT names that folder. In the commands below, `out` names the results directory, and the numbers denote CPUs; a verdict needs four processes or more.

    make all keyed && make CC=clang keyed                     # sampler, controls, C by gcc and Rust in eight links; keyed: ECDH from the first use of the key
    export BUILD=build/keyed C=1,2,3,4,5,6,7,8                # the rows of small.csv; OPTIONS=-a counts core cycles on AMD
    ONLY='sign |base|with' SECONDS_EACH=22 bash narrow.sh out $C none gcc:selected clang:selected rustc:selected gcc:plain gcc:portable rustc:portable
    ONLY='_key' bash narrow.sh out-ecdh $C none gcc:selected rustc:selected
    ONLY='8$|multiply' SECONDS_EACH=40 bash narrow.sh out-eight $C none gcc:selected rustc:selected gcc:portable
    ONLY='sign |base|with' SECONDS_EACH=22 bash narrow.sh out $C SSBD gcc:selected
    BUILD=build bash narrow.sh out $C none control            # the controls
    make go-links && BUILD=build CT_HOUSE=0 SECONDS_EACH=60 ROUNDS=2 FINE=15 bash narrow.sh out $C hook go:ifma   # Go, with SSBD by AroundSecrets
    python3 rows.py small processor=mine host=shared out/none/gcc:selected    # rows in the columns of results/small.csv (compiler=gcc for inverse:); so for the other files
    python3 comb.py && python3 routines.py && python3 solved.py               # the classes against the group
    python3 controls.py 1,2,3,4 build/0/ctgo                  # the calibration and the finer test of the Go sampler
    OPTIONS='-q 0,4' BUILD=build bash narrow.sh out-trained $C none control   # the controls after training, stride among them (x86-64, on a machine of one's own)
    make count && bash sweep.sh $C - control gcc:selected   # page walks after training (Granite Rapids, where the counter can be read); STRIDE=none, untrained
    make aim go-links && export BUILD=build LINKS=0-7 && STRIDES='8 -8' python3 aim.py $C control gcc:selected go:ifma   # the pointer probe after training
    CALLS=128 OVER=0.02 LINKS=0 STRIDES='-48 -64' python3 aim.py $C gcc:1026 gcc:avx2   # longer runs
    SWEEP=0-100000 LINKS=0 OPS='ecdsa_sign sign8' python3 aim.py $C rustc:selected   # untrained, in a sweep; without SWEEP at one place; OPS=sign, for go: alone, uses Go's own nonce
    SWEEP=8d600-8ea00 CALLS=215 OVER=0.02 TIMES=10 LINKS=0-7 OPS='ecdsa_sign ecdh_with' python3 aim.py $C rustc:1026   # a part of the sweep in depth; 1026: mulx as Granite Rapids detects it with AVX-512 hidden
    make marked && build/marked 3 && build/marked 5 p && build/marked-rust 5  # the marked line (macOS on AArch64); make marked-go for Go
    sh taint.sh && PART=no-barrier sh taint.sh                # valgrind over levels and the compilers in CCS; the portable C without its barriers
    sh valgrinds.sh RELEASED/bin PATCHED/bin                  # the controls under both builds of valgrind
    bash many.sh long $C 15 SSBD rustc:selected P-384 mul_base > rows         # a long series, with BUILD=build; build/no-rule after make no-rule, build/no-drain after make no-drain (x86-64)
    GOAMD64=v3 make key-first && BUILD=build/key-first SECONDS_EACH=24 bash many.sh long $C 28 none go:ifma P-384 ecdh_with   # Go with the scalar first
    FIXED=2 LINKS=32 SECONDS_EACH=90 bash many.sh long $C 4 hook go:ifma P-384 sign   # the same random bytes in all inputs; without FIXED, the longer processes
    LINKS=32 SECONDS_EACH=14 bash many.sh long $C 32 none go:ifma P-384 sign_nil   # deterministic signing; BUILD=build/no-loops after make no-loops
    SECONDS_EACH=24 FINE=6 ONLY=' sign(_nil)? ' bash narrow.sh out-nil $C none go:ifma   # the same by classes, beside sign
    make all no-index && BUILD=build/no-index bash narrow.sh out-plain 1,2,3,4 none inverse:mulx gcc:mulx   # with plain loads; inverse: times the inversions alone
    python3 within.py mine long/*.npz                         # the single processes of the series in long
    make OUT=build/no-rule build/no-rule/stores && python3 follow.py cache build/no-rule/@/gcc.so:selected P-384 mul_base --sample build/no-rule/sample --processes 28 --seconds 30 --cpus $C --no-smt --show 7 '--options=-p -z 71 -a'   # the word that the time follows
    make signatures && build/signatures P-384 long/*P-384.sign.none.cache/*.table > rs && BOTH=1 python3 stale.py rs long/*P-384.sign.none.npy   # a series of Go's sign against the bytes of its signatures
    BUILD=build CLASSES='^Nonce:(one-bit|random)$' CALLS=1000000 ONLY=ecdsa_sign SECONDS_EACH=25 FINE=0 OPTIONS=-t bash narrow.sh out-t $C none gcc:selected   # by the constant-rate counter (the rows have 30 CPUs in C); -a: core cycles
    python3 counts.py > results/counts.txt

Where perf allows user code to read the cycle count (on AArch64, kernel.perf_user_access), the test counts cycles in user mode. With OPTIONS=-a, it counts every cycle of the core (RDPRU; AMD, unless a hypervisor intercepts it). Otherwise it converts the constant-rate counter by timing a chain of additions. This counter moves in steps of 10 ns on AMD cores, and the judge spreads these steps out; it has a mode for the 24 MHz counter of macOS.

| file | |
|---|---|
| adapter.c, inverse.c, backend.h, small_shim.rs; go/ | the operations of the C and Rust implementations; the operations of the Go implementation, with the sampler for it |
| classes.py, kinds.py, comb.py, routines.py, solved.py, layout.c | the classes of inputs |
| narrow.sh; run.py | the test by classes and the finer test; the driver of the Go sampler |
| rows.py, counts.py | the rows of most csv files in results/, and counts.txt. Some notes in controls.csv and whole-machines.csv are abridged |
| host.sh | on a machine that nothing else uses, pins the clock frequency and sets the processor controls |
| many.sh, follow.py, stores.c, within.py, stale.py, go/signatures | long series of the finer test, their single processes, and a search for the stored word or byte on which the time depends |
| count.c, sweep.sh, go/walks | train the prefetcher of Granite and Emerald Rapids (in C by the shared train.h), and count the page walks it makes on the first |
| aim.c, aim.py, go/ctgo/aim_amd64.go | check whether it loads from words of keys and nonces that have the form of addresses |
| marked.c, go/marked | check whether ECDH leads Apple's prefetcher to load a key-dependent line |
| controls.py | checks of the Go sampler's calibration and of the finer test |
| taint.sh; valgrinds.sh | valgrind, with secrets marked undefined, following ctgrind [2], over compilers and levels; the controls under valgrind as released and as patched ([valgrinds.txt](results/valgrinds.txt)) |
| [steptaint/](steptaint/README.md) | per-instruction taint tracking for x86-64, AVX-512 included |
| [scan/](scan/README.md) | a search of live Go processes for secrets; what a signal leaves in calls of the C and Rust implementations |

[1] O. Reparaz, J. Balasch, I. Verbauwhede. Dude, is my code constant time? DATE 2017, ePrint 2016/1123.

[2] A. Langley. Checking that functions are constant time with Valgrind. 2010.
