# Figures for the twice-shifted key

`parameters.py` computes the figures in the section on forgery and in Appendix B of [signing and proving in either order under recursion](../../../notes/keys/either-order-under-recursion.md) from the scheme's parameters: the numbers of tries and trials and the signer's limits on them, the probability that the final test refuses, the bound on two masks sharing their high bits, the norms and losses in the two reductions, the terms of the bound on hiding, and the sizes in bytes. Run it with `python3 parameters.py`. Its output is in `parameters.out`.

The counts and the probability of refusal are estimates. They treat the coefficients of the shifted key, of the vector that a trial rounds and of the hints as independent, and the first two as uniform. In that model a union bound puts a refusal at $2^{-40.2}$.

[`hosts/`](hosts/) tests the rules for hosts and devices with the real signer and ideal proofs.

[`prototype/`](prototype) runs the design with real proofs, beside the recursive design.
