# aggregate

This crate brings together the verifier, prover and aggregator calls of [two-layer Moraine](../../../specs/moraine-two-layer.md) for the main form and four variants. Its only code is what joins [the verifier](../verify) to [the provers](../prove), and it takes on the verifier's assumptions. No theorem covers the provers. Apart from `forge`, which is present only when the feature `cheat` is enabled, the calls all check an object before they hand it back.

## Build, test and benchmark

The commands all need `RUSTFLAGS=-Ctarget-cpu=native`, because the provers are written with vector instructions.

    cargo run --release -p aggregate --example demo
    cargo test -p aggregate -- --include-ignored    # with a long test of an hour of one core; allow 10 GB
    cargo bench -p aggregate --bench rows
    cargo run --release -p aggregate --features cheat --example remake
    cargo test -p aggregate --features cheat --test remade -- --include-ignored
    cargo run --release -p aggregate --example dump-lists FOLDER
    cargo run --release -p aggregate --example dump-files FOLDER
    cargo run --release -p aggregate --example again -- 17-of-25    # memory over several whole runs in one process
    cargo run --release -p aggregate --example reference-inner -- runs=5 times    # the reference verifier on inner proofs

`remake` reads `levels.txt`, builds each system from it, and writes out the verifier's tables and pins, its [forged term list](../verify/vectors/forged-28.trc) and the [vectors](../vectors). Enabling `cheat` adds provers that lie and check nothing, and from them come the vectors a verifier must reject. If the feature is off, `remake` runs anyway but leaves out the 35 aggregates and the fitted values, and reports the omission. `dump-lists` emits the term list and the placement of each pinned circuit, in the format that the Lean script [`lean/run/aggregate-lists.sh`](../../../lean/run/aggregate-lists.sh) reads. `dump-files` writes the prefixes and packed lists of the module form, as the verifier's accessors give them, for [`aggregate-unpack-run.sh`](../../../lean/ties/test/aggregate-unpack-run.sh).

## Layout

The table gives, for each algorithm of the specification, its place in the crate.

| Specification | Where |
|-|-|
| Register, Rebuild, Open, Verify | `two_layer`, and likewise `ring`, `tree` and `level3` |
| VerifyEach | `two_layer` and `ring` |
| ProveInner | `Prover::prove_inner` |
| CheckInner, Aggregate | `Aggregator::check_inner`, `Aggregator::aggregate` |
| Wrap, Join, CheckMiddle | `tree::Aggregator` |
| Unregistered keys | `any_keys` |

## Tests

No theorem applies to the code in this crate. The tests run each form end to end, pin its bytes and tamper with the bytes that aggregators check. Most run only when the build targets AVX-512, as without it they take minutes.

As for the main form, the [reference verifier](../reference) accepts inner proofs at the three sizes as well as aggregates under all twelve systems, and the digest words agree with those of [the plain definition](../digest). A long test, [`tests/systems.rs`](tests/systems.rs), forms an aggregate on 24 signers under each of the 56 systems, and all three builds of the verifier accept each of them. Allow about an hour of one core in a build for AVX-512, and up to 10 GB of memory.

Since the verifiers all read the same tables, these runs are blind to a row missing from a table. That case falls to Lean's tests on the dumped lists and to the cheating prover among the tests of [the provers](../prove). `remake` and the builders refuse any round short of its target, and the tests make sure each key is the one in the specifications.

## Limits

- The crate uses the default build of the verifier. Turning on the crate's `vector` feature switches on the verifier's unsafe kernels, which have no theorem behind them, for all users of `aggregate-verify` in the program. The tests, the examples and the benchmark always turn it on ([aggregate-without-vector](../../experiments/aggregate-without-vector) repeats the whole runs with it off), and `aggregate_verify::VECTOR_BUILD` indicates whether it is on. Without the feature, registration and prover setup slow down, since the stored rows are built with it. A party whose sole task is verification should depend only on [the verifier](../verify). When the feature is on, a program that wants the build the theorems cover (only `two_layer`) verifies through [verify-portable](../verify-portable), the default build under another name. The kernels also run inside `register` and `rebuild`, and so a program of that kind, if it is the source of an identifier, registers with verify-portable and passes the list to its prover through `rebuild`.
- A single process that fills every role once occupies 0.7 to 3 GB of memory for 17 signers, 3 to 8 GB for 4,032 and 7 to 10 GB for 10,923, the figure varying with the form. Two more runs in that process lift the peak by about 15 to 75%, with 14.3 GB the highest it reaches, and once the last run ends 58 to 93% of the peak is still resident. For 683 signers, ten runs lift the peak by 39 to 77%, and in four of the five forms the tenth run was still pushing the peak up. The figures come from 43 settings, each measured in one process on 8 threads, and repeated measurements are about 10 points apart ([runs](runs/again.txt), from [again](examples/again.rs)).
- Provers and aggregators construct their tables and circuits once per list. This setup lasts seconds and is left out of the proving time.
- The calls are not constant-time, every input being public.

More is in the [page](../../../ideas/aggregate/moraine-two-layer.md) and the [benchmark rows for moraine-two-layer](../../../benchmarks/designs/moraine-two-layer.md).
