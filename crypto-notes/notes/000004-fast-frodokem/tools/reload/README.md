# Loaded words on Zen 3 and Zen 4

The tools here check and measure the rule of [chapter 5](../../writeup/5-constant-time.md#loads-on-zen-3-and-zen-4): a word loaded into a general-purpose register or the flags, or by a vector load wider than eight bytes, reaches no address, jump or register restored for the caller unless an `LFENCE` stands between them. The clauses on wide vector loads and on restored registers are additions to the rule in [note 000002, chapter 13](../../../000002-fast-p521-p384/writeup/13-constant-time.md#loaded-words-on-zen-3-and-zen-4).

Among the builds below, `tree` is the unmodified code of our Rust crate ([terms](../../writeup/names.md)), `plain` is a copy that breaks the rule, and `stamped` is a copy that timestamps every call that generates rows of A. Apart from `summary.py`, every command needs an x86-64 host and refuses any other.

```
./lint.py ../../code/src/*/asm/x86_64/*.s     # the 24 x86-64 routines
./run.sh lint                                 # also the lint's own cases and two variants
./count.py [RUSTFLAG...]                      # the compiled Rust
./cost.sh build; ./cost.sh > raw/cost-CPU.txt # cost of the rule and of its alternatives
./run.sh build; ./run.sh tag; ./run.sh forms  # timing of single loads, three minutes
./run.sh plain 640-AES; ./run.sh tree 640-AES [heap|image]; ./run.sh stamped 640-SHAKE   # placed test
./summary.py                                  # RESULTS.md from raw/
```

`check.sh quick` runs the lint and checks [raw/lint.txt](raw/lint.txt) and [RESULTS.md](RESULTS.md) against the programs' output. `check.sh full` adds a run of `count.py`.

## The lint

The script [lint.py](lint.py) assembles the files, disassembles the output, and traces each loaded word through registers, flags, calls, and memory at a constant offset from the stack pointer or from an argument. Any load that breaks the rule is reported along with the address, jump or return it reaches. A vector load is permitted if it reads no more than eight bytes from a constant, the caller's memory, or a location into which the code wrote a value not produced by any forbidden load. Any instruction unknown to the script is reported too. When passed a linked object and `--entry`, it follows compiled code starting at the named symbols.

The lint follows 12,520 instructions across the 24 routines, returns aside, and reports no load. Its self-test consists of 66 planted violations and 23 clean cases.

At an entry the lint treats the registers as clean, and it does not follow return addresses. A store through any other pointer is assumed to miss the tracked locations. The lint does not know which words are secret. That no address or jump depends on a secret is the subject of the [Lean theorems](../../lean/README.md) and [tools/ct](../ct/README.md).

## Timing of single loads

A load on these cores can transiently return a word from a different line in the L1 cache or from an earlier store-queue entry ([AMD-SB-7029](https://www.amd.com/en/resources/product-security/bulletin/amd-sb-7029.html)). The program [forms.c](forms.c) times both cases with a word W that is not used as an address by any instruction.

The cache predicts the way from an eight-bit tag, a hash of address bits 12 to 27 ([Lipp et al., Take A Way](https://doi.org/10.1145/3320269.3384746)). Measurements with [tag.c](tag.c) show that every tag bit combines two of these address bits and that bits 28 to 39 do not contribute (`raw/*-tag.txt`). Two lines with the same set and the same tag evict each other. The loop in mode `alias` reads a line containing W, loads a pointer from a slot whose set and tag match those of that line, and uses the pointer. A pass slows by up to 9 ticks of the time-stamp counter on Zen 3 and 1.2 ticks on Zen 4 if `MOV` or `ADD` loads the pointer and an access at W would cross a cache line. Loads and stores through the pointer are affected alike (t, the statistic of a sign test, ranging from 4 to 37). Mode `apart`, with different tags, shows no difference.

Mode `queue` needs no such coincidence of addresses. Its loop stores W 70 times, stores the pointer to the slot as the result of a computation that finishes late, and loads the pointer back. The same penalty occurs when `ADD` performs the load, up to 2.2 ticks on Zen 3 and 0.7 on Zen 4 (t up to 34), but not when `MOV` does.

If the load goes through a vector register (4 to 64 bytes wide) or a fence is added, |t| in these loops is under 3.5 in both modes. A jump on the loaded word produces no difference in them, and in mode `alias` neither does a return or a call through the slot. See `raw/*-forms.txt` for the output.

## Whole operations at chosen placements

Addresses 2²⁸ apart share set and tag. The program in [src/main.rs](src/main.rs) sets up a heap and a stack for the crate at a multiple of this distance and shifts one over the other in 1,040-byte steps (mode `stack`, the default). Mode `heap` lays each allocation over the previous one, while mode `image` lays heap and stack over the program's data.

A placement that makes the operation at least 200 ticks slower than the median placement is taken to have collisions. Each such placement is tested with eight secrets, timed 3,000 times apiece in random order, for the hypothesis that their mean times agree. When the statistic z, a χ² over the eight means scaled to a standard normal, exceeds 2.5 the test is rerun for four times as long, and a value above 4.5 in the rerun makes the placement a hit. Because most operations of the SHAKE sets are interrupted, the build `stamped` instead times the individual passes of the loop over A's rows, with 400 operations per secret. The table gives the hits among the placements tested for FrodoKEM-640.

| | | Key generation | Encapsulation | Decapsulation | Median error of a mean, ticks |
|---|---|---|---|---|---|
| Zen 3 | AES, `plain` | 7 of 23 | 0 of 42 | 1 of 36 | 3 to 10 |
| | AES, this code | 0 of 39 | 0 of 51 | 0 of 40 | 3 to 6 |
| | SHAKE, this code | 0 of 29 | 0 of 50 | 0 of 51 | 15 to 26 |
| Zen 4 | AES, `plain` | 1 of 29 | 3 of 41 | 7 of 14 | 2 to 7 |
| | AES, this code | 0 of 19 | 0 of 38 | 0 of 13 | 2 to 5 |
| | SHAKE, this code | 0 of 9 | none collides | 0 of 12 | 13 |

The means under `plain`, the variant described in [Cost](#cost), differ by up to 82 ticks in 293,000. Across both cores this code also has no hit in 109 placements under mode `heap` or in 379 under mode `image`. The placements tested on Zen 3 include those at which `plain` has hits. On Zen 4 this code has no hit in 69 placements at and around those of `plain`'s hits, tested whatever their time by passing `run.sh` a range, for instance `OPERATIONS=keygen ./run.sh tree 640-AES stack 60320 72000`.

Loads that run only a few times in an operation move the time by less than the error. The test covers one in 65 of the placements at multiples of 16 bytes, using eight secrets and n = 640. The SHAKE sets lack a control that has hits, and for them the test sees just the loop. The placements produce the cache form of the effect. The store-queue form is covered only where it occurs by itself.

## Loads in the compiled Rust

The script [count.py](count.py) builds `bench/plug`, the crate compiled as a shared library, and runs the lint from key generation, encapsulation, decapsulation, and the loading of a public or private key from the draft's encoding. Using [count.c](count.c), it sets a breakpoint on each load that the lint reports (a *listed* load) and prints how many times these loads execute in each operation of the six FrodoKEM sets. On a processor with AVX-512 it repeats the count with AVX-512 hidden from the crate. The script fails if, in any one operation, a single load executes more than 32 times or the loads together execute more than 1,200 times, counts that a reload inside a long loop would produce. Paths that end in a panic or a refusal are not followed, nor are those that lead into the allocator or the C library. [raw/count.txt](raw/count.txt) holds the counts for three builds with Rust 1.99.

| Build | Three operations, Zen 3 | Zen 4 | Loading a key | Most for one load |
|---|---|---|---|---|
| release | 215 to 258 | 243 to 833 | 77 to 87 | 21 |
| with frame pointers | 239 to 295 | 282 to 895 | 89 to 99 | 21 |
| with `+lvi-load-hardening,+lvi-cfi` | 4 to 6 | 4 to 26 | 2 to 4 | 20 |

## Cost

[variant.py](variant.py) rewrites a copy of the assembly so that the copy reads its stack frame with `MOV`. Of its variants, `plain` breaks the rule, with 202 listed loads across 11 routines, and serves as the baseline. `fenced` satisfies the rule by inserting an `LFENCE` after each group of such loads.

The script [cost.sh](cost.sh) builds four forms, each with frame pointers: `plain`, the unchanged code (`rule`), `fenced`, and the unchanged code with LLVM's fences against load value injection (`lvi`). The three operations of the six FrodoKEM sets are timed in every form. In the first three forms, the AES products and the scalar Keccak permutation are also timed in isolation. Lines in [raw/](raw/)`cost-CPU.txt` carry the lowest of three measurements for `plain`, in thousands of cycles, alongside the percentage by which each other form deviates from it. Ranges for whole operations appear in [RESULTS.md](RESULTS.md#cost). Timed on its own, the scalar permutation runs between 29 and 43% longer with fences.

On Zen 5 a build's measured times depend on which pages hold its file, shifting by up to 7% in a few copies out of every hundred ([bench](../../bench/README.md#noise)). Running `./cost.sh copies` times a single operation over 150 copies of `plain` and 150 of `rule`. The counts are at the end of [raw/cost-zen5.txt](raw/cost-zen5.txt).
