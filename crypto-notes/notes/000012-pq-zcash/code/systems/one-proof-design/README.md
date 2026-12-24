# The one-proof design

A prototype of [the one-proof design](../../../notes/systems/one-proof-design.md), with calculations and simulations.

## The prototype

[`cell/`](cell/) has the relation that a wallet proves, with the device, transactions and wallet proofs. [`steps/`](steps/) has the batches' parents, up to the block proof, the cover and the history proof. `bash run.sh DIR` runs the whole path, from 4,096 payments to validated block proofs, in about twelve minutes. `bash variants.sh DIR` then times the wallet's prover without AVX-512, and batches at round errors of $2^{-136}$. Its output is `variants.out`.

## Calculations

- `walk_bound.py` evaluates Lemma 4 of Appendix A at the constants of the prototype, and prints the budgets quoted in the main text and under Theorem B (`python3 walk_bound.py`). Its output is `walk_bound.out`.
- `wallet_proof.py` computes the round errors and message sizes of the wallet proof in Appendix B, and the binomial terms of Lemma 9 and Lemma Link (`python3 wallet_proof.py`). Its output is `wallet_proof.out`.
- `hiding.py` adds up the bounds of Theorems B5(b), B6, B13(c) and B14, with the terms for aborts and for seeded randomness, counts the failures of test (R2) in a small field, and evaluates the rank tests of both proofs at full size on sample challenges (`python3 hiding.py`, 15 s). Its output is `hiding.out`.
- `layer_bits.py` sums the leading terms of those bounds over several heuristic steps, for the table in Appendix C (`python3 layer_bits.py`). Its output is `layer_bits.out`.
- `storage.py` computes the storage figures of Appendix G: what covers keep, the window of nullifiers, and the probability of a false positive (`python3 storage.py`). Its output is `storage.out`.
- `consensus.py` evaluates the safety theorem of Appendix F: the capacity thresholds, those of a private chain, the comparison with [Kiffer et al.](https://eprint.iacr.org/2023/381), and the table of bits (`python3 consensus.py`). Its output is `consensus.out`.
- `forgery.py` evaluates Theorem B(ii) of Appendix A, with each assumption on one-wayness and two prices of a lookup, and the twin (`python3 forgery.py`). Its output is `forgery.out`. The unit of time comes from `call_time.c`, whose build line is at its top.
- `lag.py` runs the toy for the lag rule of Appendix C (`python3 lag.py`). Its output is `lag.out`.
- `figure.py` draws the figure of aggregation time against block size, from the saved outputs (`python3 figure.py`, which prints the SVG).

Scripts that need the prover's sizes and times read them from `measured.txt`, through `measured.py`. Simulations have folders of their own: [`judge/`](judge/) for the judge world, [`chain/`](chain/) for forks, finality and the miner's schedule, [`relay/`](relay/), [`privacy/`](privacy/), and [`state/`](state/) for the validator and the index of nullifiers.
