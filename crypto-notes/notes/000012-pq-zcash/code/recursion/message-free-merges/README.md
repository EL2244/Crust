# Merging lattice proofs without a message: parameters

`parameters.py` evaluates the formulas behind Section G of [the page of the same name](../../../notes/recursion/message-free-merges.md). It finds the heights from Lemma 6, the modulus from Lemma 7 and the rank from the core-SVP estimate. From these it computes the sizes, the counts of ring products and the bits that the bounds give, for one proof, for an epoch of proofs and for an argument that uses the witnesses. It also prints the cost per level of the deeper trees in Section C, the main figures for the attacks on our own scheme in Section F, and the example of fixed-weight challenges in Section H.

The short vector of a proof, which the page calls its body, is sized by the volume of the ball that the norm test allows. That is the length of an ideal encoding.

Run `python3 parameters.py`. It needs only `../../shared/lattice_size.py`, and its output is stored in `parameters.out`.
