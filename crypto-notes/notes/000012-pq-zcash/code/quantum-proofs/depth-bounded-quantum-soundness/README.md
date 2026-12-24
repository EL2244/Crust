# Code for quantum soundness against depth-bounded attackers

These programs go with [the bounds against depth-bounded attackers](../../../notes/quantum-proofs/depth-bounded-quantum-soundness.md). Run each script with `python3 NAME.py`; its output is stored beside it as `NAME.out`. Only `bounds.py` needs NumPy.

## The bounds

`bounds.py` first checks the norms of Section C numerically, on small cases with up to seven parallel queries.

| Label | What it prints |
| --- | --- |
| `one-cell ratios` | The two quantities that Lemma 2 bounds by $6q$, divided by $q$: the largest over random phases and subsets |
| `A^2/kp`, `exit/kp` | The squared norms of Lemma 3(a) and (b), divided by $kp$, beside their bounds |
| `entry/kp` | The same for Lemma 4(iv) at one position, for the predicate "exactly one match" |
| `parity` | The squared norm for the parity of the matches at $k$ positions, divided by $k^2p$ (Section G) |

It then prints the depths of Section I, and evaluates the theorems for its first table. Rows `seq`, `depth` and `salted` are Theorem 1(b), Theorem 1(a) and Theorem 2, and the last two are followed by $\log_2D$. Each row gives the error bits and digest bytes needed for $T=2^{128}$, and then $\log_2T$ where the bound reaches 1 with 32-byte digests, at round error $2^{-128}$ and from the digest terms alone. The last lines give the other figures of Sections E to I, and the $T$ up to which the first two rows stay under $2^{-20}$.

## The sizes

| File | What it does |
| --- | --- |
| `proof_model.py` | Counts, for a shape of [the binary-field proof](../../../notes/zero-knowledge/hiding-binary-iop.md), its bytes, positions and round errors, and the calls, multiplications and words of a circuit that verifies it. The other two scripts import it |
| `prototype.sh` | Builds [the prototype with a choice of hash](../../short-proofs/blake3-leaf-proof/hashes), and runs it on small shapes that are too weak for use. It needs Rust and AVX-512, and takes about six minutes. Lengths of proofs with three-child nodes depend on the challenges |
| `check_model.py` | Compares the model with `prototype.out`, and fails if a count differs |
| `sizes.py` | Searches for the shapes in the last table of Section I, in about six minutes |

For each parameter set, `sizes.py` prints the last circuit, the block proof, its positions and classes, the queries of a century of honest block proofs, and the wallet proof with the cost of verifying it. A shape has room for $2^{\mathrm{nb}}$ calls, $R$ rows and some lanes of multiplications. Its levels are listed as $(k,d,t,g)$: a level folds $k$ variables, has $t$ trees of $2^d$ leaves and grinds $g$ bits. The limits on trees and grinding are constants at the top of the script.
