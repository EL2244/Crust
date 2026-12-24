# Parameters for fixed-size merging

These scripts go with [fixed-size merging to a capped depth](../../../notes/recursion/capped-fixed-size-merging.md).

`params.py` chooses the lattice parameters of Section 7. Given the depth and the payload's modulus, it searches the moduli, the coarse step, the mask, the selector's digits and the layout of the fingerprint. It keeps those that meet the conditions of Lemma W, Theorem 1, Theorem 2 and the noise budget of Section 2, and takes the set with the least product of object size and key size. It prints the budget, the margins, the sizes of digest, fingerprint and keys, the ring products and committed cells of one move, primes q and Q of the right form, the radii of Lemma W alongside those of its Lean variants, the losses of Theorem 1, the mean number of leaf steps for a full list, and the core-SVP block sizes of the two Ring-LWE instances, from [`lattice_size.py`](../../shared/lattice_size.py). The sizes of the wallet proofs and the counts of local checks are inputs at the top of the file.

`tails.py` evaluates the bounds of the lemma that the norm test passes, in the page's second appendix, from which `params.py` takes the spreads. Both work in floating point.

`move.py` plants a selector, a reader and a sentinel in keys at toy size, makes one move on random children with extreme values, and prints what the duals see. It tests the algebra of the selector lemma and Lemma N. It runs in a few seconds with `python3 move.py`, and its output is `move.out`.

Run `python3 params.py`, which takes about two minutes and needs only the standard library. Its output is `params.out`. The script for [merging without names](../nameless-fixed-size-merging/) and the cost model of [the local verifier](../local-merge-verifier/) import it.
