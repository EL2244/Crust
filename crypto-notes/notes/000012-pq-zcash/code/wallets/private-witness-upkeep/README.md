# Private witness upkeep

These programs give the figures and tests in [Three barriers to private witness upkeep, and a private path refresh](../../../notes/wallets/private-witness-upkeep.md). Each `NAME.py` runs as `python3 NAME.py`, and `NAME.out` is its output.

**The barriers**

- `bounds.py` evaluates the oracle-model lower bounds in bits: state per spend, state per candidate note of a blind service, and download per note hidden among. The honest parties' query counts and the error rates are assumed inputs.

**Path refresh**

- `skyline.py` tests skylines and last-leaf paths on trees with SHA-256 nodes. It also checks the ranges for first paths and table refreshes, and computes the download sizes.

**The fold lookup**

- `lookup_small.py` checks completeness of the fold lookup, and finds the best cheating probability, on sampled tables over GF(5).
- `fold-lookup/` runs the lookup over GF(2^128) with two inputs. A toy commitment, made of Reed–Solomon encoded rows under a Merkle root, checks the linear claims. The non-linear predicates belong to the spend's main proof, which the program treats as ideal. In that folder, `RUSTFLAGS="-C target-cpu=native" cargo run --release` shows what happens with reused pads, a reused commitment, an unchecked table, a false entry and equal inputs. Seeds are fixed. The output is in `fold-lookup.out`, where "oracle" means the commitment.
- `sh times.sh` times the wallet's fold and the evaluation of the table over GF(2^192), with `field_bench.cpp`, and the hashing of the table, with `fold-lookup bench`. It needs PCLMULQDQ. `times.out` is a run on one core of the processor that it names. The times cover field arithmetic and table hashing alone, for one version of the table.
- `irreducible.py` checks that the polynomials of GF(2^128) and GF(2^192) are irreducible.
