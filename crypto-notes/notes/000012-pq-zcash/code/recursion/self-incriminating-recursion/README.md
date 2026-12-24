# Self-incriminating recursion

Three scripts for [self-incriminating recursion](../../../notes/recursion/self-incriminating-recursion.md). Run each with `python3`; its output is stored in the `.out` file of the same name.

- `sizes.py` computes the lower bounds on sizes in Section L, for $n+1=1024$ and for parameters at which the primal attack needs block size 624.
- `signs.py` checks the signs in Lemma 1: it evaluates a NAND gate on two encrypted bits, takes the column of the result that serves as the gate's ciphertext (the page's *cell*), masks it and decrypts.
- `repeated_coins.py` runs Proposition 4(b). It makes our outer proof for two witnesses with the same randomness, and recovers both.

The second and third scripts use toy parameters that give no security.
