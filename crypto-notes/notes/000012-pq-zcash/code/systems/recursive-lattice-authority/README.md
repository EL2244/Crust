# The split fold and typing, on a model

This code goes with [the page on lattice signers in the recursive design](../../../notes/systems/recursive-lattice-authority.md).

`python3 split_typing.py` prints `split_typing.out`, in about a second. It models value proofs, proofs of absence, ring proofs and the steps that join them, over a prime field with two tables of 64 entries. It runs an honest block, an unsigned spend and five attempts to create money, with and without the split fold and typing, and with the ring evaluator on and off.

Proofs show their witnesses, so the model stands for a system in which extraction succeeds. A step's circuit is a single wire, which is nonzero if the step's code refuses. The signature is a linear equation that anyone can solve, since only the checking of it matters here.

`python3 figures.py` prints `figures.out`. It derives the page's device times, its ratios of times and its term for repeated indices from the saved outputs of the folders that the page cites.
