# Comparison with other libraries

[compare.py](compare.py) builds [our ML-KEM and ML-DSA library](../../code/README.md) and 25 public libraries from source, cross-checks each with AWS-LC, and benchmarks them alongside ours on a single Linux machine, either x86-64 or AArch64. The [results chapter](../../writeup/speed.md) reports the outcome.

The libraries are AWS-LC (also through aws-lc-rs), BoringSSL, Botan, CIRCL, fips203 and fips204, formosa-libjade, Go's standard library, Graviola, hacl-pulse, libcrux, Libgcrypt, liboqs, LibreSSL, libsodium, Mbed TLS, mldsa-native, mlkem-native, NSS, OpenSSL, purecrypto, RustCrypto's ml-kem and ml-dsa, SymCrypt, Verified Garbage, wolfSSL and Zig's standard library.

```sh
./compare.py all                            # every library: about an hour to build, hours to time
./compare.py all openssl liboqs             # these two and ours, checked against AWS-LC
ALGS=kem768 MODES=w RUNS=4 ./compare.py run
./compare.py run ours                       # this library alone
FORCE=3 ./compare.py run ours               # and its 512-bit version (number 3 in fastpq.h) beside it
FORCE=0,1,2 ./compare.py check ours         # three versions against AWS-LC
```

`all` stands for the steps `fetch`, `build`, `check`, `run` and `table`. Sources, builds and raw timings go to the folder `work`. `./compare.py help` lists the environment variables.

## Requirements

[REQUIREMENTS.md](../../REQUIREMENTS.md#comparison-with-other-libraries) lists the tools, and the compilers used for the published timings. The script takes the compilers that it finds, or those named in the environment.

## Files

Each library is wrapped in a shared object with a common C interface, called a plug. Some plugs call functions that are not public, to pass in the random bytes (Go, by linkname, and LibreSSL) or to reach an experimental driver (Mbed TLS); each `lib.json` marks such calls.

| file | contents |
|:--|:--|
| [pq.h](pq.h) | the C interface of a plug |
| [plugs](plugs)/NAME | a plug, its build recipe, and `lib.json`, which records the version, the flags, the calls timed and the ways in which the library differs |
| [sources.txt](sources.txt) | address and digest of each source; Rust crates and Go modules are pinned by the lock files of their plugs |
| [builds.txt](builds.txt) | the command that builds each plug |
| [diff.c](diff.c) | the differential test against AWS-LC |
| [pqb.c](pqb.c), [pollute.h](pollute.h) | the timing program; the top of `pqb.c` describes its modes |
| [report.py](report.py) | pools the runs of several machines into speed.tsv, warm.tsv and forced512.tsv, writes builds.tsv, and prints a summary |
| [load.py](load.py) | splits back-to-back runs by the load on the core, into load.tsv |
| [carry.py](carry.py), [timed.patch](timed.patch) | builds the [variant](../../writeup/speed.md#method) of this library that the comparison times, times the library beside it, into carried.tsv, and adjusts the tables by the ratios |
| [macos.sh](macos.sh) | builds and times this library alone on macOS with Apple silicon |

## Builds

Most builds are of three kinds ([builds.tsv](../results/builds.tsv)). `NAME` runs on every timed core of its architecture, and for some libraries needs AVX2 and BMI2. `NAME-tuned` is built for a single core, detected or named by `CPU=`, using the compiler and flags we found fastest, often with hardening flags off; some libraries have several such builds. `NAME-shipped` is the usual configuration, for libraries whose `NAME` departs from it. The build `ours` is produced by our Makefile and chooses its [target](../../code/README.md#targets), the version for the core, at run time. Every build is linked four times, with its sections in different orders, and successive runs cycle through them. aws-lc-rs has its own plug and is classed as AWS-LC.

## Operations

Each cell of the results corresponds to a single operation on a single key form and records, for every build, the fastest of the `pqb.c` operations listed for it. Encoded keys are supplied as bytes, precomputed keys in the fastest form the library allows a caller to retain, and parsed keys, if the library offers that form, after import with no precomputation.

| | encoded key | precomputed key | parsed key |
|:--|:--|:--|:--|
| key generation | `keygen` | | |
| key generation and decapsulation | `keygen+decaps` | | |
| encapsulation | `parse+encaps` | `encaps_pre`, `encaps` | |
| decapsulation | `parse+decaps` | `decaps` | |
| signing | `import+sign` | `sign_ready`, `sign_once` | `sign_once` |
| verification | `verify` | `verify_pre`, `verify` | |

Our reported median speedups leave out the second row and the last column. Every library is given identical keys and messages and makes identical signing attempts, except for interfaces that draw their own random bytes (aws-lc-rs, and encapsulation through PKCS #11 in NSS). Input checks vary between libraries. In libcrux and hacl-pulse, for instance, the FIPS 203 key checks are left to separate calls that their timed one-call functions do not make.

## Machine states

Before each sample, an untimed call is made on the sample's input, followed by the step in the table.

| mode | state | step before the timed call |
|:--|:--|:--|
| `w` | warm | none; calls run back to back |
| `c` | out of L2 | a walk over 6 MB of other data and 512 KB of other code |
| `f` | from memory | the library's code and tables, the heap and the stack are flushed; a wait to 1.5 ms and the walk of `c` follow |
| `g` | after a pause | 1 ms of scalar work |
| `t` | with the work after | scalar work, which is repeated after the call to measure the time that it loses |

The comparison uses the first four. Mode `t` is for the [measurement of vector width](../ideas/README.md#vector-width).

## Reported figures

Each run collects 15 samples per input (five for signing) and reports each input's lower quartile, or its median after a pause, averaged over the inputs. Back-to-back calls use 32 inputs, and the other states use eight. Signing uses 100 messages; most of the runs behind our tables used 40 outside back-to-back calls, with a few in each state using 30. Samples alternate between libraries, except on Intel cores, where each library records its samples consecutively once scalar work has let the clock recover from the preceding library.

If a core has two threads, the ratios depend on the other thread. Setting `IDLE=r` repeats a library's samples until a probe run before and after them reaches `r` scalar additions per step of a dependent chain, as an unshared core does; `IDLE=1` reports the rates as they occur. We chose 13 for Sapphire, Emerald and Granite Rapids, and 14 for Ice Lake, Cascade Lake and Zen 3. On these six cores the builds close to the fastest were timed this way in all four states, and [all others](../../writeup/speed.md#method) without the probe, on hosts running other work.

| table | entries |
|:--|:--|
| [speed.tsv](../results/speed.tsv) | for each core, state and cell: our time (the lowest octile over runs), the fastest other library with its number of runs and its ratio, and the ratio of every library. A ratio divides another build's time by ours within one run, and the entry is the median over runs. A library is represented by its fastest build among those with at least eight runs or, if it has none, among all. The column `ahead` names a library that is over 3% faster in the median and in four runs of five, and `IDLE` tells whether the fastest was timed with the probe. |
| [warm.tsv](../results/warm.tsv) | the least time of this library over back-to-back runs |
| [forced512.tsv](../results/forced512.tsv) | on Ice Lake, the median ratio of the time under `FORCE=3` to the time of the default target, over nine runs, either with `IDLE=14` or with `pqb` timing AWS-LC in a loop on the other thread of the core |
| [carried.tsv](../results/carried.tsv) | the time of the library over that of the variant with which the tables above were measured: quartiles over 32 or 40 runs, samples alternating between the two. For the x86-64 cores, the tables above and load.tsv are adjusted by the median, cell by cell for back-to-back calls and, in the noisier states, by the median over the cells of a core, state and scheme. These runs use no probe and no busy thread. The rows `Ice Lake@3` have both builds on the 512-bit target and adjust forced512.tsv. The columns that name a library are not recomputed. |
| [load.tsv](../results/load.tsv) | the fastest other library and its ratio, separately for runs in which our time was within 10% of warm.tsv (idle) or at least 40% above it (busy); a build needs five runs of a kind |
