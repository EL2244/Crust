# Contribution of each technique

For each [technique on the front page](../../README.md#contribution-of-each-technique), [ideas.py](ideas.py) builds a version of [our library](../../code/README.md) without that technique. It checks that keys, ciphertexts and signatures do not change, and it times ML-KEM-768 and ML-DSA-65 through [pqb.c](../compare/pqb.c) with back-to-back calls on the same inputs. It also measures the Keccak routines, both vector widths (256 and 512 bits) and the profile of each operation. It runs on Linux ([requirements](../../REQUIREMENTS.md)).

```sh
./ideas.py write                                 # writes the variants into trees/; once, on any machine
RUN='taskset -c 3' ./ideas.py time 'Zen 4'       # or rounds, wide, shares; prints rows of a table
RUN='taskset -c 3' ./rates.py 'Zen 4'
```

## Tables

| table | command | columns after the first, which names the core |
|---|---|---|
| [ideas.tsv](../results/ideas.tsv) | `time` | technique, operation, microseconds with it, and the ratio of the time without it to the time with it: median, minimum and maximum of nine runs |
| [keccak.tsv](../results/keccak.tsv) | `rounds` | build, routine, cycles of a call for one block, cycles for each further block; medians of seven runs of [routines.c](routines.c) |
| [wide.tsv](../results/wide.tsv) | `wide` | [machine state](../compare/README.md#machine-states), operation, microseconds with 256-bit registers, the ratio of 512-bit to 256-bit time as above over seven runs, and microseconds lost by scalar work timed after the call, at each width |
| [shares.tsv](../results/shares.tsv) | `shares` | operation, shares of its time by kind of routine, instructions executed, and bytes of code touched, in lines of 64; from [profile.c](profile.c) |
| [rates.tsv](../results/rates.tsv) | [rates.py](rates.py) | instruction form, instructions per cycle |

The shares are computed from timer samples of the instruction address. A permutation interleaved with a row of the matrix-vector product counts toward arithmetic. The `challenge` column includes SampleInBall, the signer's products with $c$, and the checks on those products. The length of a cycle used in keccak.tsv is measured on a dependent chain of scalar additions before the routine runs, so any drop of the clock frequency under 512-bit code is reflected in the counts. The programs ran on a shared host, on a core that was idle.

## Variants

The table takes its technique names from ideas.tsv and the names of the two compared builds from ideas.py and keccak.tsv. A *call* is one Keccak permutation applied to several states simultaneously; a *schedule*, which a planner computes, assigns hashes and samplers to the states of the calls. The build `all` has every technique. The assembly is written by a generator, with the instruction order of each basic block found by a timed search, and once a block's instructions are altered that order is lost. For this reason the last five variants are compared with `listed`, the library under the generator's list schedule, whose Keccak schedules they share. The stored tables were measured on the [form of the library that the comparison times](../../writeup/speed.md#method).

| technique | build without it | builds |
|---|---|---|
| none (control) | a second copy of the library, which shows the noise of the machine | `same`, `all` |
| hashes share calls with samplers | the schedule planner emits calls that carry long hashes, for example $H(ek)$, or sampler streams, but never both, and signing generates masks on demand rather than during the commitment hash (a row of its own on the front page); neither build interleaves Keccak with arithmetic | `apart`, `unwoven` |
| Keccak interleaved with arithmetic | no arithmetic routine contains a permutation; hashes still share calls with samplers | `unwoven`, `all` |
| early exit | all polynomials of $z$ and of the low bits are checked, without the early exit of [Zheng et al.](https://arxiv.org/abs/2306.01989) | `late`, `all` |
| low bits first | the library itself, which [checks $z$ first](../../writeup/signing-time.md#order-of-the-checks); Zheng et al. check the low bits before $z$ | `all`, `low` |
| searched orders | the list schedule; the AArch64 Keccak rounds keep their searched orders | `listed`, `all` |
| searched Keccak rounds | the AArch64 rounds in plain order, with SHA-3 instructions wherever the core has them | `rounds`, `all` |
| no fence at entry | `-DFASTP_FENCE`, an `lfence` on entry to each routine ([loads in compiled code](../../code/README.md#loads-in-compiled-code)) | `fence`, `all` |
| single state on lines ([one state in five AVX-512 registers](../../writeup/keccak.md#one-state-with-avx-512)) | the four-state routine used on one state | `lines`, `listed` |
| round for Zen | the round used on Intel cores | `amd`, `listed` |
| shifted rotation offsets ([AVX2](../../writeup/keccak.md#avx2)) | the standard offsets in the AVX2 rounds | `less`, `listed` |
| two coefficients per byte | [products with the challenge](../../writeup/arithmetic.md#windows), one byte per coefficient (x86-64) | `entry`, `listed` |
| software pipelining | loops of the AArch64 ML-KEM routines in one stage | `flat`, `listed` |

## Vector width

`wide` is intended for cores that select avx512y, the [target](../../code/README.md#targets) with AVX-512 on 256-bit registers, and times it against 512-bit code back to back, out of L2, after pauses of 1 and 3 ms, and with the work after ([machine states](../compare/README.md#machine-states)). Signing uses 30 messages. The 512-bit code is the target avx512 on cores with VBMI2, of which Ice Lake is one. On Cascade Lake it is the build `wide` (the eight-state Keccak combined with ML-DSA routines that the generator writes in 512-bit registers without VBMI), and only ML-DSA-65 is timed there.
