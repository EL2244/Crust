# aggregate-prove

The provers of [two-layer Moraine](../../../ideas/aggregate/moraine-two-layer.md) and its variants, for inner, middle and outer proofs, are in this crate, together with the two checks that an aggregator runs on bytes it receives from another party. The crate also rebuilds the pinned tables from [the circuits](../circuits/README.md), and the example `remake` of [aggregate](../api) writes those tables out. The code tracks section 10 of [the scheme](../../../specs/moraine-two-layer.md) and [the proof system](../../../specs/aggregate-proof-system.md).

## Builds

The crate builds in the same five ways as the circuits, from one source tree and with the same suffixes and features. The builds `-gf128` and `-gf192`, for the rounds that run in those fields, are part of the two 256-bit builds. Off by default, the feature `cheat` adds false provers for the shared vectors (`api/forge.rs`, `api/*/forge.rs`, `outer/transcript/cheat.rs`). Its switches are process-wide.

## Running

Test with `cargo test -p aggregate-prove`, and test the other builds the same way. The demo, the end-to-end tests and the benchmark live in the package `aggregate`. `RUSTFLAGS=-Ctarget-cpu=native` enables the vector instructions. Proofs are byte-identical across flags and thread counts.

## Assumptions

The inputs (keys, messages and signatures) are all public. The code is written for 64-bit little-endian Linux. Each prover runs on its own thread pool. A panicking check is read as a refusal, and a panicking prover reports a fault. The crate will not compile under a profile or flags that abort on panic, and a program's final crate must not itself ask for abort on panic.

Verify is the sole judge of who signed. CheckInner and CheckMiddle are there only to spare an aggregator wasted work. CheckMiddle takes any depth, and anyone can deepen a middle proof by joins. So before it joins or aggregates, the caller compares `depth()` with the cap of its verifiers minus the joins still to come, its own included.

## Source layout

| Step | Where, under `src/` |
|-|-|
| the calls of each form | `api/` |
| CheckInner; CheckMiddle | `api/inner.rs`, `any_keys.rs`; `tree.rs` |
| systems from their pins; the search for layouts | `forms/` |
| inner proof: Boolean half; ring check and arithmetic table | `boolean/`; `lattice/`, `outer/exponent/` |
| witness of a circuit | `outer/context.rs`, `trace.rs` |
| outer proof (proof system, 7) | `outer/prove_outer.rs`, `keccak_layers.rs`, `linear_check.rs`, `rows.rs`, `open_outer.rs` |
| inner format; category 3 | `outer/system.rs`, `opening.rs`; `switch_level3.rs` |
| trees and the code (3, 4) | `outer/merkle.rs`, `ntt.rs` |
| fold of claims (8); `Tab` (6) | `outer/table_fold.rs`; `table_eval.rs`, `table_weight.rs` |
| term lists: cut, packed, plain | `outer/terms/`, `plain_lists.rs` |
| false provers (feature `cheat`) | `api/forge.rs`, `api/*/forge.rs`, `outer/transcript/cheat.rs` |

## Assurance

No part of this crate is the subject of a theorem. The provers are untrusted, because [the verifier](../verify/README.md) rejects the proofs a faulty prover makes. Trust falls on the code that cuts and packs the term lists and writes the pins (`outer/terms/`, `forms/pinned.rs`, `outer/most_words.rs` and the example `remake`), from which the verifier's tables are derived. That code has four safeguards. The builder compares each list with the matrices. One of the verifier's tests recomputes the keys' pieces from each list. The tests behind the Lean proofs use the verifier's own lists, together with the placements `plain_lists.rs` writes (see the circuits). For the module digest, the [reference verifier](../reference) tests what the inner proof's tables mean, but not what the outer circuit's table means.

The two checks run the circuits' verifiers on values. They have tests but no proof. Fed altered strings of each form, they refuse and do not panic (tested in this crate and, for an AVX-512 build, in `aggregate`).

The tests, which are modules under `src/` beside `tests/hostile.rs`, [rebuild the pinned systems](src/forms/pinned.rs) and compare their keys (the two fast systems near category 3 are rebuilt only in `aggregate`, and one of the two only in [its long test](../api/tests/systems.rs)). They also compare most kernels of the Boolean half to simple reference implementations on random inputs ([`boolean/tests.rs`](src/boolean/tests.rs) and the tests beside each kernel). With the prover's internal checks switched off, they prove false statements: a signature on the wrong message or under the wrong key, a false digest, a norm or a count of hints past its bound, and slots with unlisted keys in them. They run false witnesses against the matrices of the smallest outer and middle circuits of each form with registered keys, and they tamper with honest proofs. Each case is refused, and each is paired with a valid counterpart ([the mutations caught](tests/mutants.tsv)).

[An audit](src/forms/pinned/audit.rs) of the pinned matrices confirms that each call of the inner hash sits in a chain starting from a stated or fixed salt, under a listed tag and domain, with as many calls as the hash's length requires, without forks, and with one transcript to each proof. It traces each row and node of an opening's trees to words of a single transcript with the same tag and salt, each row and node of a key table to a descriptor, and each descriptor to the stated `top`, through steps that refer only to words of calls. A call with a squeeze counter, it finds, repeats the words of the call that has the same capacity and no counter, under the counters 1, 2 and so on, each used once. A second audit in the same file, of the circuits' verifiers, finds that each transcript forms one chain with its counters in order, and that each proof word lies in it or on a path to an absorbed cap. Every other call hashes a row or node of a tree, and nothing reads a digest or a capacity except the entries and the result of a path's row. Tracing stops at values read out as numbers and at sums that cancel. The audit pins the number of words before each challenge and so detects a reordering that changes such a count; it does not show the order to be correct.

Some false witnesses fail one row only. The rows tested this way are some rows that close rounds of an inner proof, some further rows of R7, and the last row of a middle proof's opening. Where no false witness violates a row in isolation, as with R7's bound on the number of signers, that row's only guards are the pinned keys and the tests behind the Lean proofs.

## Limits

Set-up rebuilds the circuits in seconds, and the five builds compile in minutes. A build made without the AVX-512 flags runs emulated kernels on any processor. That build was timed with the module digest at 17 of 25 and 683 of 1,024 registered keys (medians of five runs on eight cores: [report](../api/runs/flags.txt), [program](../api/examples/again.rs)). Its inner and outer proofs take 3.5 to 4.6 times as long on x86-64-v3 and 9 to 13 times as long on baseline x86-64. The check of an inner proof runs at about half the speed, and set-up slows by a fifth at worst. A first run's footprint is 2 to 3 GB for 1,024 registered keys, 7 GB for unregistered ones and as much as 10 GB for the largest lists. A second and a third run in the same process push the peak up by about 15 to 75%, and runs after those add to it. When the last run finishes, resident memory is 58 to 93% of the peak ([report](../api/runs/again.txt)), and the [pool of large buffers](../buffers/README.md) releases its memory only when the process exits.

Vector kernels and shared buffers are implemented with `unsafe` in this crate, inside the limits laid down in [the circuits](../circuits/README.md).

The tests and audits fall short in the following places:

- The slot fillers (`boolean/slot.rs`, `slot/masks.rs`) are compared on one slot with the generic rows of the circuit, and whole proofs do the rest of their testing. The encoder on a tail or on field elements (`boolean/commit.rs`), the zerocheck with carried claims or with public words by slot, and the drivers of the Boolean half get no testing beyond whole proofs.
- The audit of the matrices inspects which words a step of a path names but leaves its selectors unread, and the one thing it inspects about its weights is whether a word's sum is zero. It also draws no distinction between inner proofs that share a tag and salt.
