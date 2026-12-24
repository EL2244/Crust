# The lattice merge proof: figures

The code here supports [the page](../../../notes/recursion/lattice-proof-node.md), as well as the padded node of [release, then absorb](../../../notes/recursion/release-then-absorb.md).

Both scripts are plain Python 3.

- `constants.py` computes the figures of Parts 1 to 3: the core-SVP block sizes of the two keys, the errors of Theorems C and C′, and the bounds of Lemmas I0, 3, S and R. It also gives the block sizes quoted after Lemma M+ in Part 4. The terms of Theorem H are computed with [the hiding release](../../zero-knowledge/hiding-lattice-release/). It uses `../../shared/lattice_size.py`, and its output is `constants.out`.
- `pads_and_tails.py` computes the figures of Parts 4 and 5: the bound of Lemma S6, the terms of Theorems C″ and H″, the price of the solvers in strict time, the cost of cutting Gaussian tails, the losses of Lemma M+, and the caps and failure rates that Lemma Wh gives in Theorem 3. Its output is `pads_and_tails.out`.

[The prototype of the lattice-node design](../../systems/lattice-node-design/) runs an edited form of the proof of Part 4.
