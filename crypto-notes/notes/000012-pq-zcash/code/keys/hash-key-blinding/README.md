# Hash-based key blinding

Scripts for [the page on hash-based key blinding](../../../notes/keys/hash-key-blinding.md). The code calls a key proof a *row* and a challenge a *coin*. Run a script with `python3 NAME.py` in its own folder; `NAME.out` holds its output.

## The key proof

- `row/relation.py` uses `row/compiler.py` to turn the two BLAKE3 compressions of the statement into constraints on 64-bit words, and writes them to `row/prog`, for the chain identifier zero.
- `row/rowfile.py` does the same for the test ledger, and writes the files `row/prog/*.row` that name a format: shape, constraints and chain. The format constant is their hash.
- `row/verify_keccak.py` and `row/verify_blake3.py` are verifiers, for the SHAKE128 format of Section 9 and the BLAKE3 format of Section 8. The first takes the label $\psi$ beside the message, and both can be given the format constant.
- `row/simulate_keccak.py` and `row/simulate_blake3.py` run the zero-knowledge simulator on random statements, with no witness. Its proofs must pass under the programmed hash, and must fail on another message, on another statement and under the real hash. The simulators draw fresh randomness and print only sizes and counts.
- `row/forge.py` makes a forgery for each check of the two verifiers, which that check refuses and which passes without it.
- `row/field_facts.py` checks facts about the field and its bases.

`row/prove.py` is the reference prover for both formats, with every message computed from its definition. [`device/`](device/) has the prover for a Cortex-M4 and for the host, its measurements and its fault runs.

## Circuit files and the host

`run.sh MATHLIB WORK` builds the circuit files and the host's programs, on top of [the tower's](../../systems/proof-tower-machine-checks/) and [the seal's](../../shared/masked-seal/), and writes the outputs named below. `MATHLIB` is a Lake project with Mathlib built. With `PROOFS=--skip-proofs`, Lean compiles the checks without checking tactic proofs. A run then takes about 40 minutes on 28 cores. The C code needs AVX-512 with GFNI and VPCLMULQDQ, and is not constant-time.

`circuits/image.py` derives a circuit file from a parameter text. The link's circuit and the key proof's verifier are compiled from their definitions in [Lean](../../../lean/keys/hash-key-blinding/). `side_program.cpp` joins the verifiers of a group's link and key proofs, and the SHA3 call of its message, into one program for the batch or the seal.

| Text | Ledger | Lean's check | Driver |
|-|-|-|-|
| `three.txt` | three levels (Section 9) | `imageE` | `Three.lean` |
| `two.txt` | two levels, link on $(v_0,v_r)$, binding key | `imageS` | `Two.lean` |
| `three-bound.txt` | the same link under three levels | `imageW` | `Two.lean` |
| `direct.txt` | no link (Section 8) | `okPF` | `Two.lean` |

`circuits/images.out` has the sizes, and `tests.out` the digests and the verdicts, part by part and whole. `controls.py` alters the authority side in 13 ways, and lists the parts that refuse each. The variant with no link has its key proofs and its program, but no spend proof that checks the policy. `okPF` does not read that circuit, so the file carries the two-level ledger's.

In `host/`:

- `row.h` is the host's prover and verifier of key proofs. `test_row.py` compares its bytes with the reference prover's and the device's, flips bits, and makes a forgery for each check, which passes once that check is cut out.
- `plans/` makes payments on a synthetic chain, from accounts with keys $y=F(a)$. Their seeds and plan secrets come from a fixed number.
- `host.h` derives blinding words, dummies and labels, makes link proofs, runs sessions and checks uploads. Its model of a device signs, but makes none of the firmware's checks on a request.
- `sessions.h` tests Lemma 6, the ways out of Proposition 1, and proofs that are moved, mixed or made by too few members (`sessions.out`). The validator's check and the batch's program must agree on each upload. Every payment has one range, and throwaway accounts are not covered.
- `block.py` proves payments up to a block proof or a seal (`blocks.out`, and `block_sizes.out` beside the baseline). The first file also has the sizes for three and four key proofs, and three forged records of the variant with no link (`direct.py`). The baseline's circuit for three or four signatures exceeds the wallet proof's format, so its sizes are computed.
- `times.sh` (step `times`) times the baseline and the blinded keys on one core of a Xeon 8375C (`times.out`).

## Bounds

- `bounds/instance.py` counts the symbols, bytes, hash calls and layers of the key proof in Section 9, and computes the errors of its rounds.
- `bounds/figures.py` evaluates the bounds of Sections 3 to 5 and 7, with the loads at which those on hiding turn vacuous.
- `bounds/theft.py` evaluates the bounds on theft in Section 6, with the quantum terms from `level_terms.py`: classical bits for bare wallet proofs and for three levels, quantum bits for bare wallet proofs, and idle bounds.
- `bounds/row_coding.py` computes the bits that published proximity bounds guarantee for the key proof, and estimates its bytes and hash calls when it is sized on such a bound, with several mask polynomials.
- `bounds/row_shapes.py` computes the errors of the last challenge and of the multipliers, for two shapes of the BLAKE3 key proof.

The bounds on theft treat each hash mode as a random oracle, and those for three levels add terms that only the random-oracle heuristic joins. The quantum figures evaluate Theorem 3. The gate costs of hash calls, the honest loads and the slowdowns are estimates.
