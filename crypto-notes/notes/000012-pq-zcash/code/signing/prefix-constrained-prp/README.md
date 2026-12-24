# A one-key prefix-constrained PRP

These scripts go with [the construction](../../../notes/signing/prefix-constrained-prp.md). Run each as `python3 NAME.py`; its output is stored in `NAME.out`.

`prp.py` is a toy version, which reads the set $J$ from the bits of $t$ instead of hashing them, so that no two sets collide. On a domain of 2,048 inputs, it checks that the map is a permutation and that the keys for eight prefixes compute it exactly.

At a larger size, it then tries two ways for a key's holder to confirm a guess at a bit of $k$. One repeats the guess at another $t$ and looks for the same prefix. The other evaluates the prefix that the guess led to, and looks for a $w$ that differs from the holder's in just that bit. With one $J$ for all $t$, both confirm all 24 right guesses and no wrong ones. With $J$ depending on $t$, neither confirms any.

`sizes.py` computes prefix and key sizes at which each term of the bound, with constants dropped, is at most $2^{-60}$ after $2^{64}$ queries. It fixes $b$, $n$ and $\lambda$ as the page does, and picks the least $\kappa$ with $\binom{L}{\kappa-1}\ge2^n$ for each of four values of $L$.
