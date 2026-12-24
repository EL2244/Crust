# ct

`ct` lets a crate mark which of its values are secret, so that a run under Valgrind reports every branch and memory address that depends on a secret. It provides marks and a macro:

- marks, which have no effect in a normal build. `secret` flags a value as secret; `open` flags the point where the protocol makes a value public. They are read by `../../ct.sh`. In a build with `--cfg valgrind --cfg adapter`, `open` is passed on to [the tests by single steps](../../../bench/ct/wide).
- a macro, `wiped!`, which overwrites the stack after a call that operates on secrets, in every build.

## Interface

| Call | Use |
|-|-|
| `open(x)` | a number, flag or array that the specification makes public |
| `open_slice(&v)` | as `open`, for a slice or vector |
| `watch_stack(name, step)` | one step of a party or of the coordinator; [the harness](../harness) wraps each step that its meter runs, and no call outside a meter |
| `wiped!(N, { body })` | the whole body of a call on secrets; afterwards it overwrites N bytes of stack, in every build |
| `secret(x)` | a seed or key; the harness marks its seeds itself |

## Running the check

```
bash ct.sh CRATE
```

The commands run from code/. Valgrind and objdump are needed, along with debug symbols for the C library. [The Valgrind of the shared tools](../../../../../tools/ct/valgrind/README.md#the-build) also follows flags and carries, and reports divisions, floating-point operations, conditional moves from memory, heap blocks freed with secrets in them, and secret bytes left by a step in dead stack frames:

```
bash ../../../tools/ct/valgrind/build.sh valgrind-3.27.1.tar.bz2 PREFIX    # then put PREFIX/bin on the path
```

On AArch64 `ct.sh` runs with this Valgrind only. Secrets left in freed blocks, dead frames and registers are listed without failing a run, as wiping is a best effort.

Every run first demonstrates that it detects a planted branch, a planted index and a secret in two registers. With the Valgrind in the shared tools, the demonstration extends to a branch on a carry, a conditional move from memory on x86-64, a division, one operation from every floating-point class, one freed block of each kind, and one dead frame.

`bash common/ct/runs/all.sh FORM ...` runs the check over all crates. `K N` selects each N-th run, starting with the K-th.

| Form | Runs | Stored results |
|-|-|-|
| `part K N` | for each processor, one run for each crate and one for each row of [further.tsv](runs/further.tsv), which lists other examples, features and settings (AArch64 leaves out the 17 rows that set flags or levels of optimization) | [x86-64](runs/all.out), [AArch64](runs/all-aarch64.out) |
| `altered K N` | the run for every crate with [altered.py](../../tools/altered.py), which flips one bit of a message and traces a run for each way in which the example then ends; the stored runs have `CT_ENDS=99`, which traces all the ends found in place of six | [x86-64](runs/altered.out), [AArch64](runs/altered-aarch64.out) |
| `left K N` | the run for each crate, with the number of secret bytes that each step leaves in dead frames and registers | [x86-64](runs/left.out), without frazil; [AArch64](runs/left-aarch64.out) |
| `sum FILE...` | merges the verdicts of the parts | |

Each form fails if a run fails or never ends, except that altered.py names and omits a change under which the example slows by more than a factor of ten. With `CT_KEEP=FOLDER` a run that has passed is not made again until a file that it reads changes.

## Freed blocks

Each freed block holding secrets falls into one of the four kinds below, depending on which code allocated it and which code freed it. For this purpose a library means any file under `src/` except common/harness, which is treated as the example.

| Kind of block | Made by | Freed by |
|-|-|-|
| `freed` | anyone | a library |
| `handed` | a library | the example |
| `held` | the example, for values of a named type | the example |
| `own` | the example, for bytes and numbers, or as a vector that it then grew or shrank | the example |

## Assumptions

Following Langley's [ctgrind](https://github.com/agl/ctgrind), the check relies on Valgrind's Memcheck to track undefined bits through x86-64 and AArch64 code. Conditional moves and selections between registers are treated as constant-time. The Valgrind in the shared tools reports a conditional move from memory under a secret condition.

On some cores the timing of such code still varies with its data, usually by fewer than three cycles and by up to 88 ([measurements](../../../bench/ct/README.md)). With speculative store bypass disabled (SSBD) the tests no longer see these differences on Intel cores and Neoverse V2; some persist on Zen 3 and Zen 4, and all of those tried on Zen 5. The crates set no mode of the processor, apart from note 000002's fastp, which sets MXCSR or DIT inside its calls and restores them. On Linux, `cargo run -p ct --example ssbd PROGRAM` starts a program with SSBD, by [one call](examples/ssbd.rs) that a program can also make itself.

## Verification

No code in this crate is verified, and none of it is translated to Lean. When a crate that uses it is translated, `open`, `open_slice` and `secret` become [models](../../../lean/ties/Rust/Std/Models.lean) that alter no value, and [the translator](../../tools/translate.py) interprets `wiped!` as its body.

## Limitations

**What a run sees.** The check sees only the paths that one run takes, on x86-64 or AArch64, in the build that `ct.sh` produces. Each call of `open` is a claim that must be checked against the specification. Neither prefetches nor loads whose value is held in no register are seen. Because Memcheck on x86-64 loses a flag that `inc`, `dec` or a rotation leaves in place, [kept.py](kept.py) fails the run if a Rust function of the program reads such a flag. It does not judge assembly and C from other crates. Unsafe code (the module `memcheck` and the control) is present only in the builds for these tests.

**Floating point.** The check detects arithmetic, comparisons, roundings and conversions, but misses moves (also 64-bit loads and stores on x87), shuffles, sign changes and bitwise operations. Floating-point code implemented with integer instructions shows up through its branches and addresses; those findings count as floating point only within libm.

**Verdicts.** Overflow checks on secret values have a separate count, because a correct program never takes those branches. Findings in crates from crates.io and in note 000002's fastp are listed; they make the run fail only when they are in floating point or pass a secret to a system call. If Valgrind lacks symbols for a program, the run names no line, lists no block, misses conversions between floats and 128-bit integers, and fails at those places.

**Freed blocks** are reported when they hold 8 secret bytes. When a value is moved or boxed, its padding and unset parts carry old stack bytes, and a drop wipes these only where the value's type is written to do so. The result of a wiped step can keep such bytes through the wipe, hundreds of them in a field that is `None`. `ct.sh` lists the block that holds such a value if the step that produced the value also left those secret bytes behind. Bytes from an earlier step appear only in that step's count of dead frames. The list can also merge or misfile blocks:

- Because Memcheck keeps one report per chain of four calls, the allocator picks among 197 copies of its request according to block size and stack depth. Two equal-sized blocks that the same chain frees at the same depth always share a report, while other blocks can do so by chance. Blocks that one line of a library frees under the same caller are listed just once.
- When a vector grows at optimization levels 1, s and z, the chain falls short of the line that grew it. At other levels the same happens whenever the compiler does not inline the growing call, as with a VecDeque and often with collect and extend.
- Because a call that ends in a jump leaves no frame, a block that a library allocates or frees as its final action may be filed under another kind.
- Because the compiler merges identical code for types with the same layout under one name, a block may turn up under another type and be wrongly classed as `held` or `own`.
- A `held` block may contain a value dropped without a wipe or the copy that a move left behind; the stacks hold nothing that distinguishes the two.

**Dead frames and registers.** The counts include the test's own part of a step, for example a seed passed by value, and replies that the meter opens only after the step. Valgrind hides the AVX-512 and SVE registers.

**Wiping.** `wiped!` clears neither registers nor the copies of them that the system saves on a signal handler's stack, in swap or in a core dump. It overwrites the calling thread's stack as a best effort, to depths sized for optimization levels 2 and 3. At other levels, frames can extend below the wiped region, and level z in common/gauss is one such case. Under debug assertions some calls use a greater depth, which is of no help to a build that has neither debug assertions nor optimization. The limits of wiping common to all crates are described in [the security considerations](../../README.md#security-considerations).
