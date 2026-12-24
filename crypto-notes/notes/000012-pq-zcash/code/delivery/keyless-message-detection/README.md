# Code for keyless message detection

These scripts compute the figures of Section H of [the page](../../../notes/delivery/keyless-message-detection.md). They need only Python 3. Run each as `python3 NAME.py`; the saved output is in the `.out` file of the same name.

| Script | What it computes |
|-|-|
| [`lower_bound.py`](lower_bound.py) | The cases of Corollary 11 for a day's ledger, the size of a scan, the server time of a published scheme scaled to the same loads, and the allowance for false hits |
| [`sizes.py`](sizes.py) | The moduli, the length of $\alpha$ and the sizes of a table's matrix, an address and an entry, from the recurrences of Lemma 7; also the price of $\epsilon$, the setup and the number of queries in a read |

In `sizes.py` every quantity is held as its logarithm, so a printed `lg lg Q` of 591 means a modulus of $2^{591}$ bits.
