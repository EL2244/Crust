# What it costs to heal an exposed nullifier

`bounds.py` evaluates the [lower bounds on healing](../../../notes/sets/healing-exposed-nullifiers.md), and the schemes that nearly match them. It needs only Python 3:

    python3 bounds.py

Its output is in `bounds.out`. Most figures come twice, first for 100 transactions per second and then for 50,000. They count bits, reads and hash calls outside any circuit. Cell sizes, address lengths and oracle query counts are assumed inputs, which Section 9 of the page lists.

| In the output | On the page |
| --- | --- |
| `lookup`, `sharp` | Theorem 1, and its form with $H_2(\rho)$ |
| `reads`, `batch` | Reads per note and year, Corollary 1(a) and (b) |
| `labels`, `unlinked queries` | Theorem 2(a) and (b) |
| `bitmap`, `adaptive`, `filter with confirmation` | The three schemes of Proposition 3 |
| `key bits/y` | Theorem 4 |
| `local builder` | Theorem 7 |
| `seeded`, `128-bit seeds` | The errors of Lemma 2(c), and the bounds at those errors |
| `routed` | The budget of routed nullifiers |
| `Q`, `xi`, `oracle`, `hash calls` | Theorem 5 |
| `published bits` | Theorem 8 |
| `published string` | Proposition 9 |
| `life+lag`, `window` | Theorem 10(b) and Corollary 2(a) |
| `min h` | The least healing time that a bound allows on a given budget; `floors only` uses just $T=\lfloor t/h\rfloor$ |

The script also checks steps of the proofs numerically. It tests the pointwise inequalities of Theorems 1 and 2 and the bound of Theorem 2(b) on small random distributions. It checks that the bitmap schemes respect Theorems 1 and 2(a), and it evaluates the harmonic sums of Theorem 8.
