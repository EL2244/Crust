# Constants in the lower bounds for stateless signatures

The [lower bounds for stateless random-oracle signatures](../../../notes/signing/plain-signature-floors.md) are asymptotic. These scripts evaluate the page's explicit parameters, to see how large the constants are. Run each with `python3`; its output is in the `.out` file of the same name.

`parameters.py` evaluates Section 7 in floating point. Case A is Theorem 1 (verifier queries) and case B is Theorem 2 (length). Parts 1 and 2 are parts (i) and (ii) of those theorems. The output gives, in order:

1. The result of checking the proof's conditions on a grid of 5,670 settings, with the largest constant $c$ that each theorem needs on the grid and the least $t_0$. These figures hold for the settings tried.
2. The constant in $\ln T=O(\sqrt{v}\ln q)$, for three settings with $v=\lambda^2$ and $q$ a power of $\lambda$.
3. The exponent of $q$ in the cost of Theorem 1(i) at $v=10^4$, for three values of $q$.
4. For each theorem, the least number of signatures and the least security level at which part (ii) says anything.
5. At $q=\lambda^4$ and $v=\lambda/\log q$, the least level and the least number of signatures at which Theorem 1(ii) contradicts the level, for two choices of $\eta$ and $\delta$.
6. The constants that the Lean proofs take, read from the proofs, with sizes below which the Lean statements are then vacuous.

`guessing.py` evaluates Proposition 9 and Corollary 9′. It gives the limiting exponents in the example of Section 1, the exponent of the guessing forger at $v=10^4$ for three values of $q$, the constant in $q^{O(v^{2/3})}$, and the cost of the tries at the smallest parameters.
