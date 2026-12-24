# Code for set W

These programs go with [the supplement on set W](../../../notes/quantum-proofs/quantum-ledger-reductions-set.md). They evaluate its bound, test some of its lemmas on small cases, and implement its wallet proof.

## Figures and small tests

Run a Python script with `python3` from its own folder. Its saved output has the same name, ending in `.out`. The bound is evaluated with ideal values for the hash and with allowances for the honest work, as Section S20 explains.

| Path | Sections | What it computes |
|---|---|---|
| `readings/digits.py` | S13, S20 | The numbers of queries at which Theorem E reaches 1/2, 2⁻¹⁰ and 2⁻²⁰, for set W and its variants |
| `checks/term_count.js` | S13, S20 | The same bound term by term, tuned by random search. It does not use the Python library. Run it with `node term_count.js` |
| `readings/parameters.py` | S13, S14 | The wallet proof's round errors, operation counts, the bytes of a transaction and its stub, and what a reused tape reveals |
| `readings/shape_search.py` | S14 | The size of the proof body for other shapes of the seven-round proof |
| `readings/list_table.py` | S16 | On-chain bytes for each coding bound, and the errors of the block proof's levels |
| `honest-work/` | S16, S20 | Counts of the honest parties' work, of scans and of mining, and the bound on those counts. It has [its own README](honest-work/README.md) |
| `toy-build/formats.py` | S16, S21 | The round errors of the seven block-proof formats at K = 256 |
| `toy-build/scaled_formats.py` | S16 | The round errors, lengths and lookups of the largest format, scaled up to 8,192 payments at K = 1,022 |
| `toys/read_round.py` | S14 | The inequalities of Lemma S14.3 on small random operators. It uses `../quantum-ledger-reductions/toys/read.py` |
| `toys/decider_scalars.py` | S15 | The scalar inequalities in the proof of Theorem K1, on random values |
| `toys/all_or_nothing.py` | S15 | The constant in the claim on names in layers, for small cases |

All scripts in `readings/` except `shape_search.py` use [a shared library](../../shared/ledger-readings/). In `toys/`, `bash run.sh` rewrites the three outputs.

## The prototype

`toy-build/` holds the seven-round wallet proof for two inputs, with the searched key or with pins, and a test chain with epochs of 16 blocks. It has the block proof's constraints, which [the block prover](../../shared/keccak-block-proof/) reads. The test chain's blocks carry wallet proofs whole, except in the part `block`, where they carry block proofs, some of them made with one false payment. Its oracle is keyed BLAKE3, which we [assume to act as a random oracle](../../../notes/systems/hash-modes.md). With `BLAKE2B_CHAIN=1` in the environment, `build.sh` and `run.sh` take [the oracles](../../shared/flat-oracles/) as [BLAKE2b chains](../../../notes/quantum-proofs/chained-blake2b-oracles.md) instead.

It needs g++, a processor with AVX-512, VBMI and GFNI, an OpenSSL with SLH-DSA and ML-KEM, and Python with numpy, blake3 and pycryptodome. Run `bash build.sh key` and then `bash run.sh key PART`, taking the parts in the order below. Put `pins` for `key` to get the other ledger. The build links against a copy of OpenSSL's `libcrypto` in which it changes the library's name, so that the copy loads beside the one that Python holds.

| Folder | Parts | What it holds |
|---|---|---|
| `payment/` | `rows`, `proof`, `symbol` | The constraints, the prover and Check, on [shared field arithmetic](../../shared/tower-kernels/). The part `symbol`, with the key only, tests Lemma S14.2 by reading the key off the message z |
| `chain/` | `ideal`, `filled`, `real`, `tags`, `block` | Devices, wallets, pruned and full validators, and a second Check in numpy. Attacks on our ledger, run with all its rules and then with a rule left out. Random runs with a cheating user, the rules of Section S15 for signers that may refuse (`refusals.py`), and counts of hash calls by tag |
| `records/` | `records` | The block proof's constraints for Check and Tie, tested against a direct implementation, on flipped bits and on bodies that fail one test each. The line `True` in its output comes from `item.py`, which recomputes the list item in Python |
| `portable/` | `portable` | The prover for processors without GFNI, with the key only |

The first line of each source file says what it holds, and `config.sh` sets the parameters. The saved outputs are in `out/`, those on BLAKE2b chains with `-chain` in the name. They contain no timings, which are in [`bench.out`](../chained-blake2b-oracles/bench.out). A hash of the sources and flags (`SRC`, written to `src.id`) enters the proof's type, so the challenges change whenever the sources do. Keys, payments and provers' randomness come from fixed seeds, and no program is constant-time.

One line of output needs explaining: "flips of Stm: 32 taken of 692". Those 32 bytes are the history digest zid. The proof binds zid through a digest, nx, which `test_proof` does not recompute after flipping a bit. `test_abi.py` flips the same bytes at the library's interface, where nx is recomputed, and all 32 are refused.

In the code, a *form* is a transaction, a *name* is a nullifier, an *era* is an epoch, a *file* is an epoch tree, *rows* are constraints, and *coins* are challenges or a party's randomness.
