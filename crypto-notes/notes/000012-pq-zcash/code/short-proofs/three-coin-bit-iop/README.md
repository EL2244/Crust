# Code for the proof with three challenges

These programs compute the figures of [a zero-knowledge proof for bit circuits with three challenges](../../../notes/short-proofs/three-coin-bit-iop.md), and run the protocol. The prover and verifier for the page's parameter sets are in [`full/`](full/). The programs below run from this folder with `python3`, and `NAME.out` is the output of each. The environment variable `JOBS` sets the number of processes for the two searches.

| Program | What it does |
|-|-|
| `search.py` | Searches for the smallest body, given a number of hash calls, a level and a budget for the encoded data |
| `variants.py` | Does the same for the two-challenge variant, for budgets of 64 and 128 MB, and for level 256 |
| `bounds.py search.out variants.out` | Rebuilds each three-challenge parameter set with integer domains and agreements, checks the hypotheses, and gives its round errors, bytes, hash calls and the bits of Theorem 6. For the eight sets at 512 MB it adds the cost of decoding, and part (c) under the faster decoder |
| `exact.py` | Repeats the four sets at level 100 and 512 MB in exact arithmetic. It adds their largest bodies, the effect of the extra fold and of a faster decoder, and the bits of the two-challenge variant |
| `blake3_layout.py` | Checks the gates of Lemma 6 on a BLAKE3 test vector, on 4,000 altered traces, and on all 5-bit additions |
| `toy.py TRIALS PART` | Runs the prover, verifier and simulator of the compiled three-challenge protocol at toy size. It needs numpy |

Sizes and hash calls are means over the opened positions, and the calls count hashing only.

## The toy

The toy packs bits into an 8-bit field, and folds over a 16-bit one. It uses BLAKE2b for its trees, SHAKE256 for its challenges, and a generator that is not cryptographic for the prover's randomness. A *control* removes one check or breaks one hypothesis, to show that a test notices. `toy.out` has the parts in this order:

| `PART` | What it tests | Trials in `toy.out` |
|-|-|-|
| `sound`, `fold` | Honest proofs, cheating strategies and their controls | 30 |
| `partial` | A cheater who fits only some of the columns | 600 |
| `hide` | Equal views from two witnesses, and the simulator | 30 |
| `mixed` | A first matrix whose columns mix a true and a false assignment | 300 |

## Names

The Python code says *coin* for a challenge, *row* for a parameter set, and *bracket* (or `sq`, `br`) for the extra fold. It writes `eQ` or `eta` for $\eta$, `g` for $a_0$, `ps` for $`p^{*}`$, `ks` for $`k^{*}`$, and `m2p` for $`m'_2`$.
