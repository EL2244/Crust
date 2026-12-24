# The extraction bound for merged proofs

`merge_bound.py` evaluates Theorem 1 of [merging and cutting proofs](../../../notes/recursion/merging-cutting-proofs.md), which bounds the probability that an extractor fails on a tree of merges. It also searches for the extractor's best parameters. Scripts in other folders import it, and it needs numpy.

The figures are for classical attackers, ideal oracles and collisions at the generic cost. The module computes the round errors of merge proofs with one or two slots, and takes the other errors as constants. That of the final proof comes from Appendix A of that page. Those of the wallet proofs and the four-slot merge proof come from Corollary S4 and Section 5 of [the Keccak instance](../../../notes/recursion/merging-cutting-proofs-instance.md).
