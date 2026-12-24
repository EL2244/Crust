# A device that shifts its own lattice key

These scripts compute the figures of [the page of the same title](../../../notes/signing/device-shift-signer.md). Each needs Python 3, the first two with NumPy, runs in a few seconds, and has its output in the `.out` file of the same name.

- `distance.py` evaluates the bound of Theorem S(b) in double precision, from Lemmas 4 to 8 and Theorems 4 and 5 of [the scheme for the standard verifier](../../../notes/keys/stock-verifier-key-shift.md). For a bound that holds for all but $2^{-x}$ of the matrices, it allots $2^{-x-1}$ to the low term of $\bar e_1$, $2^{-x-6}$ to each of the other eleven terms, and $2^{-100}$ to $\varepsilon_H$.
- `refusals.py` estimates how often the device refuses, taking the shift, the rounding error, the response and the low bits of the commitment to be independent and uniform. The limits on coefficients get a union bound from the exact distribution. The limits on counts get Chernoff's bound with a sampled moment, except that the limit of 75 hints is simulated directly.
- `sizes.py` computes the bytes of key and signature for each set of tests, the norm bounds of Theorem S(a), and the terms for seeded randomness and for a retry.
