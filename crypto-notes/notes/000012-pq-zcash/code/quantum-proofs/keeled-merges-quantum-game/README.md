# Keeled merges: size models and small checks

These programs go with [the page on keeled merges](../../../notes/quantum-proofs/keeled-merges-quantum-game.md). Run a script from this folder with `python3 NAME.py`, and compare with `NAME.out`. Only `commutator.py` needs NumPy.

## Sizes (Section E)

- `model.py` is the size model. It evaluates the terms of Theorem 1, searches for the shape of a cover's proof under the round errors of Proposition 2, counts the hash calls, products and words of a child's check, sizes the keel, and adds up the time of the rewound program.
- `merge.py` prints the figures of Section E: covers of 2, 8 and 64 covers like themselves, other keels, other budgets, and the comparison with the bound for sponges. Each cover is sized until it meets Theorem 1 at its own $q'$ and $T'$. The unit times come from [`proof_times.out`](../three-hash-ladder/proof_times.out), [`sizes.out`](../three-hash-ladder/sizes.out) and [`rates.out`](../../recursion/keeled-escrow-nodes/rates.out). It runs for a minute or two.
- `limits.py` prints the model's allowance for the work of Verify, the bytes per second on chain, the entries that pointers must reach, and covers of 8 and 64 at $b=2^{-20}$. It reads `merge.out`, and runs for a minute or two on three cores.
- `seal_size.py` counts the bytes of a seal, front end included, and evaluates both bounds of Theorem 2 at other budgets.

## The decoder of the keel (Proposition 3)

- `decoder.c` is the list decoder, over GF(2^64), with a counter on its multiplications. It needs the PCLMULQDQ instruction, and its first line says how to compile it. The arguments are the length, the dimension and the degree. It runs seven tests, and prints for each the members planted, found and listed, and four counts: interpolation, the choice of a point, the roots and their lifts, and the encoding of candidates. `sh decoder.sh` writes `decoder.out` in about four minutes.
- `decoder_cost.py` has the formulas for these counts, which `model.py` uses. As a script it checks them against `decoder.out`.

## Checks (Sections C and D)

- `commutator.py` computes the norm of the commutator of a compressed query with the read of a two-level tree, for hashes of 2 to 5 bits. Each line ends with that norm and the bound of Lemma 1. The last line leaves the addresses out of the inputs, a case that the lemma does not cover.
- `seal_toy.py` runs the seal's decoder against classical cheating provers over the field of 257 elements. It makes one query per level, so that cheating succeeds often enough to count. It then counts bad folding challenges on sampled words, for comparison with Lemma 4.
- `erasure.c` counts the multiplications of the erasure decoder over a 31-bit field. Its first line says how to compile and run it. `erasure.out` has lengths 2^16, 2^20 and 2^22 at rate 1/4, with 3/8 and 1/2 of the columns erased.
