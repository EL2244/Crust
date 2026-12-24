# Code for the inner protocols of a proof tower

These scripts compute the round errors on [the page](../../../notes/short-proofs/tower-inner-protocols.md), and try its arguments at sizes small enough for a cheater to win now and then. They need only Python 3, and run from this folder. `NAME.out` is the output of the command shown.

The scripts use short names: *leaf* for a wallet proof, *top* for the block proof, *client* for a copy of the program, *coin* for a challenge, *row* for a constraint and *ground bits* for grinding bits.

## The figures

`rounds.py` lists the rounds of the wallet, batch and block proofs, with their degrees and grinding bits, and counts the history proof's steps and hash calls. It also computes the mean cost of grinding, and the number of classical queries to an ideal hash at which the bound of Theorem 5 and Lean's variants of it reach 1. The rounds follow Sections 4 to 7, and the shapes of the opening tests come from [`levels.tsv`](../folded-tower-openings/levels.tsv). The lengths of the batch proof's five inner products are those of [its schedule](../../shared/wallet-proof/batch/run.out). A round grinds the fewest bits that give an error of 2^-132, unless the script fixes a larger number for it.

## The algebra

`identities.py` checks the bases, the skip sum and the Gram matrix. Over GF(16), it counts the bad challenges of eight kinds of round, for every message, and those of the block proof's multiset test, for a random sample of pairs of lists. It also tries the bit planes of Lemma 4 on 8-bit words, with each closing constraint left out in turn.

`dual_basis.py` checks the identity behind step 5 of the wallet proof, at random points.

## Small copies of the protocols

`toy_leaf.py 4000 1` (about ten minutes), `toy_batch.py 1000 1`, `toy_top.py 500 1` and `toy_history.py 2100 1` run the four inner protocols over GF(256), without their opening tests, against a greedy cheater. The arguments are the number of runs for each kind of false table, and a seed. Each pass rate is printed beside the bound that the rounds' degrees give. A cheater who nearly attains the bound can land on either side of it. Two of the wallet proof's five rates, 0.312 and 0.317, lie above its 0.311, by less than the standard error of 0.007.

Each script also runs *mutants*, which leave out a challenge, a check, a constraint or a residual, and which the cheater then beats almost every time. `gf.py` holds the field and the rounds that they share.

`degenerate_coins.py 150 1` runs honest provers of the four small protocols, with challenges pushed onto 0, 1 and the interpolation points.

## Small copies of the hash formats

`format_games.py random 1500 1` and `format_games.py directed 600 7` play the game of Theorem 5 for the three formats, with short digests and a lazily sampled function. They check the proof's four invariants up to the first hit, and compare the rate of hits and bad challenges with the bound. The outputs are `format_games_random.out` and `format_games_directed.out`.

As a control, they also run seven mutants of the proof's rules for placing queries and barring digests. Each mutant breaks an invariant in at least one format and one of the two modes, though several do not in every format.

`filler_format.py` runs the history proof's format, with free fillers and an index mask, against a malicious oracle. Its control gives a squeeze a free byte, which takes the cheater well past the bound.
