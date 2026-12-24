# Scripts for the lower bounds on hash calls

These programs compute the figures in [Lower bounds on the hash calls needed to check an object against its digest](../../../notes/recursion/foreign-object-absorption.md), and test its lemmas. The Python scripts need only the standard library. Run each from this folder. The `.out` file of the same name holds its output.

## The bounds

`floors.py` computes the least number of calls for any verifier (Theorem 3), for the one-piece bound, for fixed wiring (Theorem 1) and for typed wiring (Theorem 2). The output labels these `any`, `one`, `fixed` and `typed`, and its headings carry the letters of the page's sections. The script also gives the figures for caps, root-down verifiers (Theorem 4), walks, single paths, small sets, folds, trees with an honest digest, clustered paths, chained calls and the five-input mode.

`tree_floors.py` finds the lower bounds for complete trees by branch and bound, both for any verifier (Lemma 3(d)) and with a fixed limit on the calls at each depth (Lemma 3(c)).

Both scripts search their free parameters over grids, which can only weaken the bounds.

## Tests of the lemmas

`toy_tests.py` runs three tests. On graphs of four nodes, it checks exhaustively that planting (Lemma 1) keeps the root, and leaves the object and oracles uniform. It computes the cost of core and sample on small branching wirings, and compares it with Lemma 4. And it compares the cut of Lemma 5 with the bounds of Theorems 1 and 2 on random wirings.

`toy_weighted_planting.py` repeats the planting test, again on four nodes, with the producer's randomness, the digest's extra string and a graph that depends on the object (Proposition 1). It then hill-climbs over wirings of full size, looking for one that violates Lemma 5, and finds none.

## A search over layered walks

`layered_walks.c` searches at random over shapes of layered walks, and estimates for each the cost of a cover with many cores per layer. The search is heuristic, and is the evidence for the conjecture on layered walks in Section H. Its stored output comes from these commands:

```sh
cc -O2 -o layered_walks layered_walks.c -lm
./layered_walks 88573 7788 196 1 300 0 | sort -rnu | head -10
./layered_walks 88573 7788 177 1 300 1 | sort -rnu | head -10
```

The arguments are the number of nodes, the budget in 256-bit slots, the number of calls, a seed, the number of trials, and whether data may also sit in input bits beside the slots. The first column of the output is bits per call. The draws depend on the C library's `rand`.
