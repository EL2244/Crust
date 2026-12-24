# Code for the padded-message prototype

These programs go with the appendices of [Unlinkable re-proofs for any hash](../../../notes/zero-knowledge/unlinkable-reproofs.md), whose main text has [its own folder](../unlinkable-reproofs/). In the code, "coins" are the prover's randomness, and a "native" check is one made outside the circuit. Each `NAME.out` is the output of the program of that name.

## Scripts

Run each with `python3` in its own folder.

- `coset_leaf.py` computes the exact chi-squared divergence of a coset leaf over $\mathrm{GF}(8)$, for all Hankel keys and five digest functions, and compares it with the bound of Lemma B.3. It also shows what happens for the worst leaf value and for plain salts, which the bound does not cover.
- `shapes/search_p1.py` searches for hiding proof shapes that can verify one or two proofs of their own shape, and for non-hiding merge shapes. It aims at 128 bits per round, and at 148 to allow for a chain of $2^{20}$ steps.
- `shapes/search_p2.py` searches for hiding shapes at 256 bits per round, with 384-bit digests.

Both searches take their round-by-round errors from `shapes/soundness.py`. Their cost column counts the work of the commitments, in butterflies and hash calls.

## The prototype

`prototype/` is the Rust crate `reproof`. Proving, re-proving and merging are all one recursive step, with coset leaves, the padded messages of Appendix D and the simulation trapdoor of Appendix E. The field and hash come from `../../shared/blake3-proof`. The crate needs AVX-512, so build it with `RUSTFLAGS="-C target-cpu=native"`.

| Command | What it does |
|-|-|
| `cargo test --release` | Runs the tests |
| `cargo run --release --bin reprove -- TYPE...` | Prints the counts, bytes, time and memory of each step |
| `cargo run --release --bin leaf -- SHAPE` | Does the same for a proof without children |
| `sh counts.sh` | Prints bits per round, capacities, gate counts and the largest object for the circuits of Appendix G |
| `sh bench.sh` | Prints their times, mean sizes and peak memory on one thread, and names the processor |
| `python3 mutate.py` | Removes or weakens each of 13 chosen constraints in turn, and lists the tests that then fail |

The circuits are listed in `shapes.sh`, which also shows how to write a `TYPE` and a `SHAPE`. Four environment variables change a run of `reprove`: `TRUE=1` draws true randomness from the hardware source, `REPS` sets the number of repetitions, `ONLY` selects one circuit type by its number, and `PADS=1` counts the hash calls that padding takes. `tests.out` lists the passing tests, in alphabetical order.

The application is minimal: a base statement of one hash call, a hidden path and a hashed merge. The trapdoor's public string is a constant, and statements carry no clock. Condition (C), that the circuit accepts whatever the check outside it accepts, is tested rather than proved. A masked shape may have salts of 7, 8 or 9 words, or plain 32-byte salts for comparison, and recursive steps take 9. The code is not constant time.
