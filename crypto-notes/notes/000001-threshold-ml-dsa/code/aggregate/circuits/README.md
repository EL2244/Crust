# aggregate-circuits

This crate defines the statements established by the proofs of [two-layer Moraine](../../../ideas/aggregate/moraine-two-layer.md) and its variants. It holds the circuits inside which an inner verifier runs, the fixed tables, and each proof's parameters and round errors. The verifier's pinned term lists and keys are generated from it. It is an implementation of [the proof system](../../../specs/aggregate-proof-system.md), [the inner proof](../../../specs/aggregate-inner-proof.md) and [the tree](../../../specs/moraine-tree.md).

## Builds

Because a prover works in several fields simultaneously, the same source is built in five configurations, each a separate package:

| Package | Features | Field of challenges | Role |
|-|-|-|-|
| `aggregate-circuits` | `wide`, `module` | 256 bits | the module digest |
| `aggregate-circuits-ring` | `wide` | 256 bits | the ring digest, the tree, category 3, unregistered keys, most flat forms |
| `aggregate-circuits-gf128` | `small`, `gf128` | 128 bits | the rounds of an outer proof |
| `aggregate-circuits-gf192` | `small`, `wide` | 192 bits | the Keccak layers near category 3 |
| `aggregate-circuits-narrow` | none | 192 bits | the registered flat form at category 1 |

All inputs are public. Supported targets are 64-bit little-endian machines running Linux or another Unix system that [the buffers](../buffers) support. The `cheat` feature ([src/cheat.rs](src/cheat.rs)) is disabled by default. It can alter one sent word and omit two rules, namely the first claim of a fold and the requirement that the bitmaps in a join be disjoint. No pinned table is built with a rule omitted.

## Build and test

Run `cargo test -p aggregate-circuits`, then repeat the command for every other package. The vector instructions are enabled by building with `RUSTFLAGS=-Ctarget-cpu=native`.

## Layout

| Step | Where, under `src/` |
|-|-|
| fields, inner hash, transcripts (proof system, 1 to 3) | `outer/field.rs`, `hash.rs`, `transcript.rs` |
| constraint system (5): one verifier, checked, recorded or run | `outer/context.rs`, `layout.rs`, `place.rs`, `tile.rs` |
| tables, term lists, keys (6) | `outer/system.rs`, `terms.rs` |
| inner format (tree, 2) | `outer/system/check.rs`, `keccak_layers.rs`, `linear_check.rs`, `rows.rs`, `opening.rs` |
| fold of claims (8); round errors (9) | `outer/fold.rs`; `ledger.rs`, `list_bounds.rs` |
| inner proof: slots and Boolean half; ring check and arithmetic table | `boolean/`; `lattice/` |
| the inner verifier and the outer relations as circuits | `forms/` |

## Verification

Lean proves that the matrices of the two-layer forms enforce their relations (`fidelity` in Aggregate.Built, RingForm, High and Unregistered) unless the inner hash collides or a fold is false. The result assumes distinct keys for a form's systems and, in the module and ring forms, that registration runs ExpandA. A separate Lean proof (Aggregate.Trees) shows that the matrices of the tree form, the variant that merges proofs recursively, also enforce their relations, assuming nothing beyond the tests described below.

All of these proofs accept as given the term lists and placements that this code outputs. [A compiled program](../../../lean/run/aggregate-lists.sh) tests the 31 term lists written out by this code, along with their placements, and compares them with [stored SHA-256 digests](../../../lean/run/aggregate-lists.last) ([its record](../../../lean/run/aggregate-lists-run.last)). For all 31 lists, scripts have the Lean kernel check the tests that appear as hypotheses of the theorems ([module form](../../../lean/run/aggregate-kernel.sh), [ring form and near category 3](../../../lean/run/aggregate-kernel-ring.sh), [unregistered keys](../../../lean/run/aggregate-kernel-unregistered.sh), [tree](../../../lean/run/aggregate-kernel-tree.sh); records [1](../../../lean/run/aggregate-kernel.last), [2](../../../lean/run/aggregate-kernel-ring.last), [3](../../../lean/run/aggregate-kernel-unregistered.last), [4](../../../lean/run/aggregate-kernel-tree.last)). The `dump-lists` example of [the package aggregate](../api) writes these files. The [refinement proof](../../../lean/ties/Refine/Aggregate/Main.lean) covers [verify](../verify); it does not cover this crate.

The tests cover every form. Most are modules under `src/`, while [tests](tests) holds two short checks of public calls. The modules [solve the slot circuits](src/boolean/meaning.rs) bit by bit and compare the results with FIPS 204, [check the arithmetic table](src/lattice/inner/meaning.rs) against the formulas of the ring check, [search the outer circuits](src/forms/free_words.rs) for free words, and fail if an inner key [differs from its pinned value](src/forms/tests.rs). The changes that the tests catch are listed in [tests/mutants.tsv](tests/mutants.tsv).

## Limitations

- Because placement is heuristic, editing a circuit or the placer changes the pinned tables.
- The vector kernels and the routine that writes a witness contain `unsafe` code. The justifications given next to the `unsafe` blocks have not been proved. The tests run under [sanitizers and Miri](../../tools/README.md#sanitizers-and-miri).
- Round errors are computed with floating-point arithmetic.
- The field of challenges is written twice, in `boolean/field.rs` and `outer/field.rs`, and [a test](src/forms/tests.rs) checks that the two agree.
