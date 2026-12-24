# An exact linear test for many addresses under one lattice key

These scripts compute the figures of [the page](../../../notes/delivery/exact-linear-test.md) and run its scheme with toy samplers. They need Python 3 and numpy. `bash run.sh` regenerates every `.out` file but `kernels_time.out`. Each script except the library `wallet_model.py` also runs alone as `python3 NAME.py`, and the three `toy*` scripts take the arguments named in their first lines. The outputs of `toy.py` are `toy_small.out`, `toy_q27_1x2048.out` and `toy_q27_8x256.out`.

| Script | What it does |
| --- | --- |
| `instance.py` | Computes the tail bounds, radii and volume terms, the sizes of a clue and an address, the terms of Theorem 1, and the figures of Theorem 3 |
| `instance_decimal.py` | Recomputes the tails and volume terms in 60-digit decimals |
| `block_size.py` | Gives the core-SVP block sizes of the instance and of the session instance |
| `counts.py` | Checks Lemma 2, the bound θ, the pooled shadows and the tail bounds, at sizes where they can be counted or sampled |
| `toy.py` | Runs the scheme on honest clues, extreme clues and unissued pairs, and again with one condition deleted at a time |
| `toy_event.py` | Compares the rate of the event in the proof of Theorem 1 with its bound |
| `toy_mutants.py` | Measures how often issuing an address fails, and shows what goes wrong without inner values or the dither |
| `one_address.py` | Checks the identities of Theorem 3 on small instances |
| `coarse_digit.py` | Tries a tag outside its range, and the conjectured variant that publishes a coarse digit |
| `mix_toy.py`, `mix_bounds.py` | Run mixes of clues without proofs, and estimate the terms of Theorem 6 |
| `wallet_model.py`, `price.py` | Count the bytes and server work of the sketched protocol by the formulas of Appendix D, and choose the packing that sends the fewest bytes |
| `packing.py` | Runs the packed evaluation of Appendix D at full size, and compares its noise with Lemma 7 |
| `kernels.c` | Measures the rates of the server's four kernels on one core |
| `relation_cost.py` | Estimates the cost of proving the clue relation, with BLAKE3 for its hashes |

The page's instance is `q27`. The toys run it with n = 2048 split as 1 × 2048 and as 8 × 256, and the costs use the first split. In the code, `Be` is the page's B_u and `th` is θ. In the cost model `Q`, `d0`, `dg`, `L`, `g1` and `dm` are Appendix D's q', m_0, m_1, d, G and Δ_m.

The samplers and oracles are toys, and nothing runs in constant time. The cost model's inputs from other pages are at the top of `wallet_model.py`, which takes the size of the fetch from [the model of abort-safe PIR](../abort-safe-linear-pir/models/record_bytes.py), and the traffic of tag lookup from [the model of batch lookup](../private-batch-lookup/costs/fixed.py).

`kernels.c` needs clang, AVX-512 and the C sources of BLAKE3 in `$BLAKE3`. `sh kernels.sh` builds it and prints the median of five runs. `kernels_time.out` is from one core of an Intel Xeon Platinum 8488C.

Two kinds of extreme clue in `toy.py` follow a top singular vector. Singular values come in equal pairs here, so the figures on the `aimed` line can vary slightly with the linear-algebra library.
