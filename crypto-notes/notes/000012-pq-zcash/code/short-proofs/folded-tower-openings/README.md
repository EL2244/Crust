# Scripts for folded Reed–Solomon towers

These programs compute the errors in [Folded Reed–Solomon proofs are sound when close tables lie on few lines](../../../notes/short-proofs/folded-tower-openings.md), and test its lemmas over small fields. They need Python 3 with NumPy, and g++. Run each one in this folder. Its saved output is in the `.out` file of the same name.

| File | What it does |
| --- | --- |
| [`levels.tsv`](levels.tsv) | Lists the shapes of the tower design: two wallet proofs, the 28 levels of the batch and the block proof, and the three levels of the history proof |
| [`level_bits.py`](level_bits.py) | Chooses $a$, $j$ and $D$ for each level, and checks its rounds in exact arithmetic. It also computes the running example, the history proof with $a$ tuned, and level 0 of two proofs of the recursive design (Pool and Seal) |
| [`totals.py`](totals.py) | Makes the same choices, and prints the most points that the extractor decodes from, the largest oracle and, for the batch and each block proof, the errors without grinding and the expected hashes of grinding |
| [`seed_pairs.py`](seed_pairs.py) | Computes the table after Lemma 6, of what published bounds guarantee for the polynomial-multiplier test. It lists and checks the agreements and certificates for bound (J), and searches for the most that any number of seed pairs could give |
| [`line_toys.py`](line_toys.py) | Tests Lemmas 1 and 4, coded samples and the lifting step of Lemma 5 (argument `a`), and Lemma 2 and the triples of Lemma 3 (argument `b`). It runs both by default |
| [`near_coins.cpp`](near_coins.cpp), [`near_coins.sh`](near_coins.sh) | Test Lemmas 1 and 4 exhaustively, by counting the challenges that have a survivor when the survivors do not lie on one line |

Each test in `line_toys.py` also tries a *mutant*, a statement made too strong on purpose, which fails on at least one shape. The small fields test the steps of the proofs. They are too small for the bounds $\eta$, $G$ and $N_0$ to be reached, and no test runs a whole tower.

## Reading the output

Bits are $-\log_2$ of a round's error, with grinding counted on an ideal oracle. `level_bits.py` and `seed_pairs.py` round them down. The code says *coin* for a challenge, *leaf* for a wallet proof, and `top0` to `top6` for the seven formats of the block proof.

A level on way (i) is printed as its name, $R$, $l$, $\log_2n$, $k$, $t$, the grinding at the points and at the samples and folds, the number of samples (less three if coded), $(a,j,D,\mathcal{J})$, and the bits at the samples, folds and points. The labeled figures that follow analyze the same level in other ways. A lower figure is a weaker guarantee for the same columns and grinding.

| Label | Meaning |
| --- | --- |
| `coarse` | Bits at the points, with the weaker constants of the second Lean development in the page's Section 7, under [`lean/shared/recursive-ledger`](../../../lean/shared/recursive-ledger) |
| `t-1`, `t-2` | Bits at the points, with one or two fewer columns |
| `cited` | Bits by published bounds: unique decoding, or Theorem 5.12 of [Dao, Kominers and Thaler](https://eprint.iacr.org/2026/2056) |
| `onlyC` | Bits by Lemma 5 alone, with no list charged to the claim protocol or the merging |
| `ratio` | $A/\sqrt{kn}$ |
| `a`, `cert`, `list` | The agreement that `onlyC` chooses, its certificate and Johnson's bound there |
| `value` | Bits of an extra value at that list size, without grinding |
| `foldC`, `fold5.3` | Bits at the folds with that certificate, by Lemma 5 and by Lemma 5.3 of Dao, Kominers and Thaler |

A line after these levels gives the range of each figure over all 27. There `cap of the 1.5 Johnson radius` is the most that the points could give at an agreement of $n(k/n)^{1/3}$.

Level 0 of the batch uses way (ii). Its three lines, `U form` 0, 1 and 2, use Lemma 4, the weaker constants, and Theorem 4.9(2) in [Arnon, Boneh and Fenzi](https://eprint.iacr.org/2026/680). In the history proof's lines, `cert` is the certificate $(\omega,d_1,d_2)$, `lgN` is $\log_2$ of the number of bad challenges in a fold, and `value` gives the bits of the extra value, which the last level does not have. In the wallet proofs' lines, `Johnson` is what their points would give at the Johnson bound.
