# Code for *A Security Proof for FAEST v3*

Here are two implementations of FAEST v3.0, one in the folder `first` and one in `second`, together with checks of its constraint system and constant tables, the scripts that compute the tables of bounds in [the paper](../paper.pdf), and demonstrations of three misuses of a signer that leak the key. Both implementations follow the pseudocode of the specification and are written to be read; they are slow and not constant-time. On test vectors, their signatures agree byte for byte with those of [the Lean definition](../../lean/README.md) and of the FAEST authors' reference code, version 3.0.3. Wherever the specification can be read in two ways, [second/AMBIGUITIES.md](second/AMBIGUITIES.md) notes the reading we adopt.

## Requirements and usage

Running the scripts requires Linux on an x86-64 processor with PCLMULQDQ; Python 3.11 to 3.13 with `numpy`, `mpmath` and `cryptography`, at the versions in [requirements.txt](../../requirements.txt); and `gcc` and `g++` (tested with 13.3) together with the OpenSSL headers (3.0). PARI/GP (`gp`, tested with 2.15) is an extra requirement of `constraints/check_bits_needed.py`. On Debian and Ubuntu the system packages are `build-essential`, `libssl-dev` and `pari-gp`. The scripts in `bounds/` need only `mpmath` and run on any processor. Tables and test vectors are taken from `../../lean`. The first time it runs, each implementation compiles a small C helper in its own directory.

```
python3 -m venv ../../venv && . ../../venv/bin/activate
python3 -m pip install -r ../../requirements.txt
sh check.sh                    # runs all but check_reference.py, and should end with "All checks passed."
python3 check_vectors.py first 128f   # each script also runs alone; this one for an implementation and a set
```

A complete run needs around 20 minutes, and the longest script is `constraints/check_constraints.py`.

## The reference code

Comparing against the reference code is a separate step, since it requires a build of [faest-ref](https://github.com/faest-sign/faest-ref) at the tag `v3.0.3`, with meson 1.1 or newer and ninja:

```
git clone --branch v3.0.3 https://github.com/faest-sign/faest-ref
(cd faest-ref && meson setup build --buildtype=release && ninja -C build)
python3 check_reference.py faest-ref
```

## Scheme and tables

The tables below use these terms. Version 3 constructs some masks from garbled gates and performs multiplication via the Chinese remainder theorem, using constant tables (the moduli $M_i$ and bit matrices, including $W_{\mathsf{tree}}$) organized into 8 sets for the twelve parameter sets. One reading of the specification hashes the key `k` into the signer's randomness; another hashes `x || k`, with `x` the public plaintext. FAEST′, described in [the paper on threshold signing](../../potluck/README.md), is the variant that hashes the message last. [The Rust code](../../potluck/rust/README.md) implements it. A last challenge counts as *admissible* if its grinding bits are zero and its opening is small enough to be included in the signature.

| Script | Result |
| --- | --- |
| `first/faest.py`, `second/faest.py` | The two implementations. |
| `check_reference.py` | The 8 table sets equal those of the reference code. Our implementations reproduce 12 of its vectors. It reproduces 50 of ours (the 36 shared with Lean, the 2 in which the counter of the PRG wraps, and 12 of the Rust code), accepts the three that hash `x \|\| k`, and rejects the 60 signatures that fail one check of the verifier. |
| `make_vectors.py` | Makes the 8 table sets, the 39 vectors and the 2 vectors with a wrapping counter in `../../lean` from fixed seeds, and fails unless the files there have the same bytes. With `--write` it writes them. |
| `check_vectors.py` | Checks the 8 table sets and the 39 vectors used by the Lean development: 36 that both implementations sign, and 3 that hash `x \|\| k` in place of `k`, which the second signs and both verify. Both also sign the 2 vectors with a wrapping counter, and reject the 60 signatures of `../../lean/Test/kats_rejected.json`, each of which fails one check of the verifier. The script also compares the second implementation's Rijndael-192 and -256 with `constraints/rijndael.py`, on two vectors each. |
| `first/test_end_to_end.py` | Signing and verifying succeed for all twelve sets at the specified sizes, and modified signatures, keys of the wrong length, a secret key that does not fit the public key and one with both low bits set are rejected. |
| `second/selftest.py` | The second implementation's own tests pass, and on 12 of its 24 vectors it rejects a change in any field and the same faulty keys. |
| `first/crt_tables.py` | Regenerates the tables following Appendix B of the specification, with the specified 312, 504, 696 or 704 gates, and prints the counts of gates and rows that the paper quotes. Where the appendix leaves a choice open, it makes the choice of the reference code. |
| `tables/check_tables.py` | Confirms that the tables have the properties on which the proofs for v3 depend. It also accepts other tables as arguments. It does not check that $W_{\mathsf{tree}}$ is injective or that the $M_i$ are irreducible, which some theorems on FAEST′ assume. |
| `first/estimate_padm.py` | Estimates by sampling that a last challenge is admissible with probability between $2^{-14.7}$ and $2^{-8.2}$, and compares the paper's table of derived parameters with the computed one. |
| `bounds/padm_lower_bound.cpp` | Shows, without sampling, that a last challenge is admissible with probability at least $2^{-17.1}$. |

## Constraint system

(F1) through (F5) are the facts about fields and about the AES maps that the paper uses to prove the constraints correct.

| Script | Result |
| --- | --- |
| `constraints/check_constraints.py` | Facts (F1) to (F4) and the building blocks of the constraints hold for every input, and the whole system is correct for sampled keys. |
| `constraints/check_layers.py` | Fact (F5) holds, and the indices in the key schedule are correct. |
| `constraints/check_wiring.py` | Checks symbolically that each constraint is identical to the textbook relation for Rijndael. |
| `constraints/check_bits_needed.py` | If the checks that the witness is binary are removed, the other 81 constraints of EM-128 can be satisfied without a key. |

## Gate labels and misuses

| Script | Result |
| --- | --- |
| `first/gate_label_test.py` | The label of a gate that the verifier cannot compute is the key plus public values, so it tests a guess of the key. If game G9 in the specification's proof of Theorem 10.42 samples the masked witness $d$ independently of the mask $u$ (reading (a) in the paper's notes on the specification's proofs), a distinguisher that knows the key tells it apart from game G8. Random wrong keys pass a test on two gates 225, 166, 195 and 180 times out of 200,000 on the four sets tested (128f, EM-128f, 192f and EM-256f), and keys at distance one pass once in 704 trials; none of 20 wrong keys per set passes the test on all gates. |
| `misuse/two_sets.py`, `misuse/wrong_public_key.py`, `misuse/second_counter.py` | The three misuses, with counts and commands in [misuse/README.md](misuse/README.md). |

## Bounds

A2 and A2\* are the [assumptions](../../SOUNDNESS.md#assumptions) that concern AES used under many keys.

| Script | Result |
| --- | --- |
| `bounds/quantities.py` | The table of the quantities that appear in the bounds. |
| `bounds/rom.py` | The table of classical security levels, the small terms and conditions on lengths in its proof, the levels for strong forgery and message binding, the term for a sponge, and the expected costs of key search. |
| `bounds/qrom.py` | The table of quantum security levels and the variants that the text quotes. |
| `bounds/lean_rows.py` | The numerical rows of the quantum statements in Lean: each entry holds and is the largest that does, and the first three rows, taken from A2, also hold with the paper's ideal-cipher values in place of the assumed ones. Also compares Lean's values for A2 and A2\* with the assumed one. |
| `bounds/specification.py` | The table of the specification's printed bounds with the marks on entries that are or become void, the quantum entries after the paper's repairs to four steps of those proofs (asserted to move as the text says), and the figures in the notes on the specification's proofs. |
| `bounds/multi_user.py` | The figures for multi-user security and multi-target search. |
| `bounds/ideal_cipher.py` | The figures in the section on the assumptions and in the appendix of ideal-cipher bounds. |
| `bounds/generic_attacks.py` | The figures in the section on generic attacks. |
| `bounds/values.py` | Each formula at a few points, hashed to 400 digits, so that a change to a term too small to move a figure is still noticed. |

The four scripts behind the tables (`quantities.py`, `rom.py`, `qrom.py`, `specification.py`) read the printed entries from the LaTeX sources in `../tex`, through `bounds/paper.py`, and fail when a computed value differs; `rom.py` and `qrom.py` also check the left half of the table in the introduction, and `lean_rows.py` the right half. They compute the bounds by taking either ideal-cipher or heuristic values for the assumptions on AES, so their figures hold for AES only as far as those values do.

Each script's output is stored in [bounds/out](bounds/out); `bounds/check.sh` fails whenever a run differs from it. The stored values pin the formulas at the points that `bounds/values.py` chooses. That the formulas match the paper's is confirmed by reading.

## Mutants

[tools/mutate](../../../../tools/mutate/README.md) tests the checks themselves by changing one operator, number, condition or statement of a program at a time. It mutates the scripts in `bounds/`, the two signers `faest.py`, the scripts for the bounds of the Potluck paper and the estimates of the third paper (the sets `bounds-…`, `model-…`, `potluck-scripts` and `schnorr-estimates` of [mutants.toml](../../mutants.toml)). The other programs, and the assertions that compare with the papers, are not changed.

| Programs | Changes | Survivors |
| --- | --: | --: |
| `bounds/` | 4,574 | 117 |
| the scripts of the other two papers | 1,992 | 61 |
| the two implementations (a sample) | 849 | 79 |

Survivors are the changes that no check notices. A change counts as noticed if it makes a check run out of time, as 29 do. No survivor changes a printed figure, a signature or a verdict, except two that a test outside their set refuses and two that need all $2^{32}$ counters to fail. [mutants-survivors.txt](../../mutants-survivors.txt) gives the reason for each. The counts are in [results](../../results/).
