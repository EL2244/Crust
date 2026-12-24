# Lean proofs for the hash-based ring signature

`CheckCombination.lean` proves parts (a) and (b) of Lemma 2 in [the hash-based ring signature and one-message transaction](../../../notes/keys/hash-ring-signature.md). Part (a) states that the combined constraint $\Gamma$ vanishes on an honest vector. Part (b) states that on a vector that is not true, $\Gamma$ is zero for at most a fraction $d^{*}/|K|$ of the challenges. Everything the file declares sits inside the namespace `RingRelationChecks`.

## The model

$K$ may be any finite field of characteristic 2. A table (`Tab`) is a finite set of rows with entries in $K$ and an arbitrary number $m\ge 1$ of coordinates for $\chi$ and $Z$. Every row comes with a separate pair of subsets of the two selectors' entries, of sizes $d_t$ and $d_b$. Any assignment that gives distinct rows distinct pairs is allowed, and the order given on the page is one of them. Both selectors use the same challenges $\rho$. An input (`Inp`) consists of two selectors, given by their sets of ones, and a line, whose entries may be arbitrary elements of $K$. A constraint is a polynomial in the challenges, in the same form as on the page, under these names: `es` for weight, `mem` and `memRing` for membership, and `defects` for balance. Also, `chunk` denotes $\Pi_i$ and `val2` the second input's value. `comb` corresponds to $\Gamma$, and `frac` is a fraction of all the challenges. Each bit vector is represented by the natural number that has those bits as its binary digits, and `Indep` expresses independence over $\mathbb{F}_2$.

## The theorems

| | Ring | Transaction |
|-|-|-|
| Lemma 2(a) | `ring_complete` | `tx_complete` |
| Lemma 2(b) | `ring_sound` | `tx_sound` |

The theorems for transactions hold for both chunk widths and for any number of chunks, given `Fits`, stated below, and independent coefficients for the defects and, in `tx_sound`, for the values. `tx_complete` also takes $d_t\ge 1$. Their hypotheses are satisfiable at P1. `instance_P1` provides the independent coefficients in the field of $2^{128}$ elements and a table of any $2^{26}$ rows in the shape $46,2,75,3$. `fits_exists` gives $f$, $\phi$ and the true carries for any values and any allowed $\mathsf{net}$. `not_true_of_empty` gives vectors that are not true, for an empty table and values that do not balance. `Instances.lean` puts these together on a full table: `ring_P1` and `tx_P1` apply all four theorems, the latter to two real inputs with outputs that balance and with outputs one unit too large.

The proofs turn on the following main steps.

- `combine`: if every constraint has degree at most $d$ in the challenges, then either their combination vanishes for at most a fraction $(d+1)/|K|$ of them, or every constraint vanishes for all of them.
- `es_weight`, `chk_ok` and `coin_part_count`: if an input's constraints vanish for all challenges, then its selectors have weights at most $d_t$ and $d_b$, and the input's line and value agree with some row of the table, or it is a dummy of value zero.
- `lucas` and `defects_iff`: a chunk's sum is below 16, and for $`s<4`$ the coefficient of $\xi^{2^s}$ in the chunk's polynomial is bit $s$ of that sum. Hence, for independent coefficients, the defects are zero precisely if all the carries are the true ones.
- `adder` and `adder_complete`: the first carry is 0 and the last is $\phi$, by the definition `cin`. Both theorems assume independent coefficients and `Fits`: the values have $N$ bits, for $N$ the width of all chunks together, and $f$ and $\phi\in\{1,2\}$ are the ones that the public amount prescribes, $\mathsf{net}+1=f-2^N(\phi-1)$. Provided the defects vanish, the value defined by the adder balances over the integers. For balanced values, the true carries make the defects vanish.

The page handles the degrees of Lemma 2(c) and the arguments about oracles and trees.
