# Benchmarks

The timing programs live in this directory, together with their output. Unless another run is named, the times that the chapters quote for our Rust crate `fastfrodo`, its assembly routines and liboqs 0.15 come from the main run, on eleven processors. A [second run](#comparison-with-other-libraries), on eight of those processors, provides the comparison with wolfSSL, liboqs 0.16, and the FrodoKEM team's code. Tables for whole operations are in [RESULTS.md](RESULTS.md), and tables for single routines are in [kernels/RESULTS.md](kernels/RESULTS.md). [tables.py](tables.py) produces both from the output in `raw/`. The final two sections of RESULTS.md come from [summary.py](summary.py) and cover the ranges across the tables, how the runs compare, and the arithmetic behind sizes and port bounds. [The page of terms](../writeup/names.md) explains the names of variants and routines and the labels in the tables. The tests for leaks through timing are in [ct/](ct/README.md).

## Repeating the run

The tools are listed in [REQUIREMENTS.md](../REQUIREMENTS.md). The following commands build the crate, liboqs and the timing programs into `out/`, time them, and regenerate the tables. Any processor outside the eleven has to be added to `CPUS` in [data.py](data.py), and to the groups of processors in the other scripts.

```
[OQS_TARGET=NAME] [S2N=SOURCE] ./build.sh PATH_TO_LIBOQS_0.15      # out/*.so and the timing programs
./run.sh > raw/CPU.txt                                             # about twenty minutes
./tables.py                                                        # RESULTS.md, kernels/RESULTS.md
```

Comparing with other libraries needs a PQCrypto-LWEKE source tree in `TEAM` and a wolfSSL source tree as a second argument. `run.sh others` measures only whole operations. It goes through every library for one operation before starting on the next.

```
[OQS_TARGET=NAME] TEAM=SOURCE ./build.sh PATH_TO_LIBOQS_0.16 PATH_TO_WOLFSSL_5.9.4
[VARIANT=WORD] [GATE=1] ./run.sh others > raw/others/CPU.txt
./tables.py
```

`VARIANT` selects the crate's routines where the processor model is not reported. On systems that report one thread per core, `GATE=1` switches on the test for an idle sibling thread, which exists for x86-64 only.

Four short runs answer single questions.

```
./run.sh pages > raw/pages/CPU.txt     # decapsulation from copies of the code in other pages
./run.sh ports > raw/ports/CPU.txt     # aarch64: mixes of instructions, and the routines
./run.sh trim > raw/trim/CPU.txt       # the crate's operations, also with glibc keeping freed memory
./run.sh sibling > raw/sibling/CPU.txt # decapsulation beside a load on the core's other thread
```

## Timing programs

Timing uses a separate process for every operation of every library. Intel processors need this separation because their clock depends on which instructions the core has executed recently. By a library we mean a shared object that exports its operations by name. The crate gets this interface from [plug/](plug/), and the other implementations get it from [plug_oqs.c](plug_oqs.c), [plug_wolf.c](plug_wolf.c), and [plug_team.c](plug_team.c).

| Program | What it times |
|---|---|
| [solo.c](solo.c) | repeated calls: 150 ms of warm-up, then 200 ms of calls in blocks of 2 ms, and the median over the blocks; the time of a block is the median over its parts of 50 µs or one call, which leaves out most interrupts |
| [kb.c](kb.c) | single calls, the median of 41, in each of the four conditions below; on x86-64 it needs `CLFLUSHOPT` |
| [after.c](after.c) | the clock of the scalar code that follows one call or 10 ms of calls, and the time that this code loses over about 4 ms |
| [pages.c](pages.c) | repeated calls from 200 copies of a library's code, each mapped in turn at the same address, so that only the pages differ |
| [sibling.c](sibling.c) | repeated calls as in solo.c while the core's other thread is idle, runs scalar code or runs the same operation, and the speed that this load keeps; beside a load, a block counts only if both threads ran the program for 98% of it |

Single calls are timed with the L2 cold, with the process's memory flushed from every cache, after a 10 ms pause spent in scalar code, or after one pass through a workload of 32, 512 or 896 KB. When a workload is run, the program additionally measures how much time its next pass loses.

Repeated calls to the crate's operations are measured both with keys already loaded and starting from encoded keys. For encoded keys, encapsulation first loads the public key and decapsulation first loads the private key, from either the FrodoKEM draft's encoding or the key-generation seeds (the seed form). Loading a public key, and loading a private key in the draft's encoding, are also timed alone. A single encapsulation begins from the encoded key, while a single decapsulation uses a loaded key.

## Additional builds

`build.sh` makes four kinds of library beyond the crate (`ours.so`) and the other FrodoKEM implementations.

- `ours-options.so` is the crate plus two switches for timing variants the crate passes over on a processor able to run them. `FASTFRODO_CPU_DISABLE` masks processor features from detection, while `FASTFRODO_VARIANT` overrides the selection of routines, with its possible values listed in [bench.rs](../code/src/kernels/frodo/bench.rs). The tables label each of these timings with the setting that produced it, for example `ours-no-inner` for runs where Keccak is not interleaved in the matrix product, or `ours-baseline` for runs where AVX-512 and VAES are hidden on x86-64 and the SHA-3 instructions are hidden on Arm.
- `kernels.so` invokes the [individual routines](kernels/), while `ports.so` executes mixes of independent instructions.
- `ours-madd.so` and `kernels-madd.so` are the [variants without `VPDPWSSD`](alt/).
- `s2n.so` packages the [s2n-bignum](https://github.com/awslabs/s2n-bignum) Keccak routines so they can be compared with the crate's. It is built when `S2N` names an s2n-bignum or AWS-LC source tree. The timed routines come from AWS-LC 5.9.0. AWS-LC 5.11.0 has these files unchanged, and it is the version found in the `aws-lc` folder of the aws-lc-sys 0.46.0 crate.

The crate's builds are cross-checked. Whichever build runs first writes out, for each parameter set, a key, a ciphertext, and the shared secret that ciphertext carries. Every subsequent build must load that key and recover that secret. On top of that, each build checks a round trip under its own key.

## Machines and builds

The files `raw/CPU.txt` come from a single run on the processors listed below. In the tables, x86-64 processors appear under the names of their cores and Arm processors under product names. The timed routines are the ones in this tree. The Rust code around them was timed without the [unused ends](../writeup/5-constant-time.md#the-allocator) of heap blocks and, on Arm, without the landing pad ([`bti c`](../SOUNDNESS.md#processor-model-t1)) before each routine and the barrier after DIT is set. [Chapter 5](../writeup/5-constant-time.md#vendor-guarantees) puts that barrier at under 20 ns.

| Name in the tables | Part (x86-64) or core (Arm) |
|---|---|
| Granite, Emerald, Sapphire Rapids | Xeon 6975P-C, 8559C, 8488C |
| Ice Lake, Cascade Lake | Xeon 8375C, 8259CL |
| Zen 5, Zen 4, Zen 3 | EPYC 9R45, 9R14, 7R13 |
| Graviton 4, 3, 2 | Neoverse V2, V1, N1 |

The Graviton 3 machine has 64 KB pages and the others 4 KB. `raw/other-arm.txt` comes from a twelfth core, Neoverse N3, and was recorded without liboqs. The routine tables give it [a separate section](kernels/RESULTS.md#a-core-with-the-sha-3-instructions-on-both-vector-ports). The short runs in `raw/pages/`, `raw/ports/` and `raw/trim/` were made separately on Zen 5, the four Arm cores and Granite Rapids respectively, using machines with the same cores. The run in `raw/sibling/` was made likewise on Granite Rapids, Sapphire Rapids, Ice Lake and Zen 3, and its tables give the median of seven repeats.

These are all shared machines in the cloud. When a process starts, [quiet.py](quiet.py) picks the quietest core and the process is pinned to it. On cores with two threads, a sample is kept only if the sibling thread is idle both before and after it, and a process that has too many samples discarded under this rule is rerun. The main run repeats each measurement three times. In 17 of its 9,137 cells, such reruns add a fourth repeat. Table entries are the minimum over the repeats, with two exceptions: for the time lost by the code after a call, the median is reported, and the [summaries of calls after a pause](RESULTS.md#the-median-repeat-after-the-pause) show the median and the range of the repeats.

Rust 1.99.0 compiles the crate in release mode with `target-cpu` set to x86-64-v3 or neoverse-n1, and memory is allocated by glibc. At 1344-AES on x86-64, glibc's allocator hands freed memory back to the kernel during key generation and during operations that load a key. When glibc retains that memory, these operations are [5 to 7% shorter](RESULTS.md#time-saved-when-glibc-keeps-freed-memory-) on Granite Rapids. In the main run, on the x86-64 processors, loading a public key [adds](RESULTS.md#encapsulation-from-the-encoded-key-µs--what-the-load-adds-µs) [10 to 33 µs](RESULTS.md#estimates-and-differences) more to a 1344-AES encapsulation than the load [takes alone](RESULTS.md#load-of-a-public-key--of-a-private-key-from-the-drafts-encoding-µs). On Arm the excess is 1 to 3 µs.

[liboqs](https://github.com/open-quantum-safe/liboqs) 0.15.0 (Open Quantum Safe; [Stebila and Mosca](https://www.douglas.stebila.ca/research/papers/SAC-SteMos16/), SAC 2016) is built with gcc 13.3, clang 18.1 and OpenSSL 3.0.13. Four builds are made per machine: a generic one and three tuned to the processor, one of which is compiled with clang and another of which uses OpenSSL's AES. A table cell reports whichever of the four is fastest. `OQS_TARGET` is set to `neoverse-n1+crypto`, `neoverse-v1+crypto+sha3` or `neoverse-v2+crypto+sha3` on Arm. In this release the name FrodoKEM denotes the draft's ephemeral sets (eFrodoKEM), which is why the liboqs builds run those sets, whereas the crate is timed on the standard sets. Randomness for the liboqs builds comes from a counter, but the crate's timings include the cost of the system's random source. Builds are checked with a round trip before they are timed.

The main run reads cycle counts for Granite Rapids and Zen 5 from the user-mode counter. Counts for the other processors are the time multiplied by the clock frequency, and the frequency is measured after every 2 ms block with a chain of dependent instructions. As a result, these counts include time spent in the kernel. Both methods apply on Granite Rapids and Zen 5, and there the two [differ](RESULTS.md#cycles-from-time-and-clock-against-the-counter--more-least--median--largest-over-the-cells) by at most 0.8% at the median and by less than 9% in every cell of the routines and of the crate's operations.

## Comparison with other libraries

The data in `raw/others/` cover repeated calls and, at n = 976, single calls after a pause, on Granite Rapids, Ice Lake, Cascade Lake, Zen 5, Zen 4, Zen 3, Graviton 3, and Graviton 2. All four libraries run the standard sets. A build is timed only after it has passed a round trip and recovered the shared secret from the key and ciphertext produced by the crate. The compilers are gcc 13.3 and clang 18.1, and OpenSSL is version 3.0.13 on x86-64 and 3.5 on Arm. Each cell of the tables gives the fastest build.

| Library | Builds |
|---|---|
| [wolfSSL](https://github.com/wolfSSL/wolfssl) 5.9.4, from the crate wolfssl-sys 5.3.0 | x86-64, with `--enable-intelasm`: gcc with default options; clang tuned to the processor; the same without the AVX2 single-state Keccak, without AVX-512, or without both |
| | Arm, with `--enable-armasm`: gcc with default options; clang tuned to the processor; clang with the SHA-3 instructions, with SVE, or with SME |
| liboqs 0.16.0 | the four builds described above |
| [PQCrypto-LWEKE](https://github.com/microsoft/PQCrypto-LWEKE), commit `e1edeb3a`, folder `FrodoKEM` | gcc or clang, with or without OpenSSL, at `OPT_LEVEL=FAST` on x86-64 and `FAST_GENERIC` on Arm; on x86-64 also clang with OpenSSL at `FAST_GENERIC` |

wolfSSL's configure options and the value of `OQS_TARGET` are listed at the top of every file. On Zen 5 that value is `znver4`. As with the crate, wolfSSL is timed in two ways, with loaded keys and from encoded keys. Its key objects are created a single time, its keys and working memory are 64-byte aligned, and a counter supplies its randomness. liboqs and the team's code always begin from encoded keys, and the latter takes its randomness from the system's random source.

Each machine of this run is a four-processor virtual machine on a shared host, and its processor model is identified from its instance type. Except for Cascade Lake, which here is a Xeon 8275CL, these are the models listed in the table above. Because SVE was unavailable on Graviton 3, wolfSSL's SVE routines did not run and the tuned builds were compiled without it. The Granite Rapids machine reported no model, and there the crate ran as `ours-options.so` with `VARIANT=no-inner`, which is what detection selects for that core. The Zen 5 machine's clock varied between 3.3 and 4.4 GHz, which is why its ratios for repeated calls are computed from time multiplied by clock.

## Noise

For repeated calls in the main run, the slowest repeat trails the fastest by a per-processor median of 0.1 to 1.2%, and by no more than 3.9% in nine cells out of ten. After the 10 ms pause, the gap is at most about 6% in nine cells in ten, the exception being Zen 3 at 39%. Figures for each processor appear in [RESULTS.md](RESULTS.md#noise).

On Zen 5 the time of an AES decapsulation also depends on the pages that hold the code. Of [200 copies](RESULTS.md#decapsulation-on-zen-5-from-200-copies-of-the-code-in-other-pages-thousands-of-cycles) of a library, as many as 8% run repeatably slower than the median, by as much as 7% (details in [chapter 2](../writeup/2-x86-64.md#interleaved-keccak)). In the main run, `ours-options.so` with interleaving enabled lands in the range of the slow copies, at 74 µs for 976-AES, against 70 µs for `ours.so` running the same routines. Hence the interleaving gain quoted in this note [compares](RESULTS.md#976-aes-decapsulation--less-time-than-ours-optionsso-without-the-interleaved-keccak) `ours.so` with `ours-no-inner`.

The second run's files each pool one to four invocations of `run.sh others`, three repeats to an invocation, and retain the `solo` and `pause` lines. A process produced no repeat if its sibling thread stayed busy through seven attempts, and a cell of repeated calls contains anywhere from 1 to 12 repeats. On every processor, the median repeat in the median cell is [at most 2.2% above the fastest](RESULTS.md#noise-of-the-second-run-repeated-calls), and in nine of every ten cells it is no more than 6.6% above (on Zen 5, measured as time multiplied by clock). Calls that follow the pause [scatter widely](RESULTS.md#the-same-in-the-second-run) on Granite Rapids, Ice Lake, Zen 5 and Zen 3. The crate's repeated-call times for the three operations differ from the main run's by 3% or less on five processors. They are longer on Zen 3, by up to 6%, and on Zen 5, by between 3 and 13%, and shorter on Cascade Lake, by 11 to 13%.
