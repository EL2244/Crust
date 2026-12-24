# Bounds and times for the BLAKE2b chain

`bits.py` evaluates the flat ledger's bound on supply integrity with ideal oracles and on the chain, for Section 3 of [the page on the chain](../../../notes/quantum-proofs/chained-blake2b-oracles.md). Run it with `python3 bits.py`; `bits.out` is its output.

It treats the base set, set W and set A. The round errors enter as inputs. For the base set they come from `../../systems/flat-ledger-theorems-details/sizing/payment_proof.py`, and for W and A from `../../systems/flat-parameter-set/classical_cells.py`.

`bench.sh` builds every wallet prover of the flat design on both oracles of [`shared/flat-oracles`](../../shared/flat-oracles/) and times them on one core, for Section 4. Its first lines say how to run it. `summary.py` writes `bench.out` from the runs in `bench_runs.out`.
