# Scripts for the bound on unlinkable signing

These scripts go with [A bound on how often a seed can sign unlinkably from ideal primitives](../../../notes/keys/unlinkable-signing-rates.md). They compute its figures, evaluate its constants on floating-point grids, and try steps of its proofs on small cases. Run one with `python3 NAME.py`. Its output is stored in `NAME.out`.

| Script | What it does |
|-|-|
| `figures.py` | Computes the linking advantages and the pool of keys in Section 1, the figure for replies in Section 8, and the forger's constants in Theorem 13(b). |
| `retries.py` | Computes the ratio in Lemma 2 exactly on tiny schemes, with and without closing. One scheme falls to 1/10 without closing, against the lemma's 1/2. |
| `overlap.py` | Tries the overlap inequalities of Theorem 6(a) and (d) on random set systems. |
| `counting.py` | Tries the counting in Theorem 6(a) and (b) on every case of a small size, and in Theorem 6(d) on random cases. It also tries the product bound behind Theorem 7 on two runs. |
| `rings.py` | Tries the counting in Theorem 8(a), with a deliberately overstated inequality as a control. |
| `chain_rule.py` | Computes the product in the proof of Lemma 11 exactly on tiny schemes. Its control is a reader that peeks at unread cells, and exceeds the bound. |
| `constants.py` | Evaluates the constants of Lemma 12 and Theorem 13, and the sum in the proof of Theorem 16. At several sizes it finds the least $s$ that $\mathcal{F}(s,q)$ allows, and prints it beside the asymptotic value $`v^{*}`$ and the one-time figure $\lambda/\log q$. |
| `quorum.py` | Compares the verifier queries that Theorem 15(a) forces with the theorem's closed form. |
| `practical.py` | Finds shapes for the pool's tree, and evaluates Theorems 6(b), 9, 10 and 15 at practical sizes. |
| `slot_ring.py` | Runs a toy version of the ring in Section 9 whose members each send one certified reply per slot. Its tails read other devices' replies, so Theorem 6(a) does not apply, and its overlaps fall below that bound. |
