# Barriers to rerandomizing proofs: scripts

Two scripts for [the barriers to rerandomizing proofs in the random-oracle model](../../../notes/zero-knowledge/rerandomising-proof-barriers.md). Run each with `python3 NAME.py`. Its output is stored in `NAME.out`.

`bounds.py` computes the figures of Section I: the queries that the reductions make, the errors at which the barriers apply, and the number of runs covered for a rewinding extractor, also with short salts or seeds and against quantum search. It also gives the field sizes of Section F. It assumes that proving takes $2^{22}$ queries, and that checking, rerandomizing and checking again take as many. The rewinding figures leave out the hiding error of the underlying interactive oracle proof.

`toy_cheater.py` illustrates the cheater of Section C on a toy scheme. The toy's output copies a few oracle values from a pool of common points, and the script varies the size of that pool. It chooses $M$ and $N$ so that the two fractions in the bound of Lemma 3 total 25%. With $N-1$ public runs in each learning session, as in the lemma, the cheater is rejected in 12 to 15% of trials. With only one run in each, it is rejected in up to 40%, which is above the bound: the common points that the final session's runs touch have then not been learned.
