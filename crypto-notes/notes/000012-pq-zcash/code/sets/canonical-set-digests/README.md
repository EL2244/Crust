# Scripts for the lower bounds on merging canonical set digests

These scripts evaluate the bounds of [the page on canonical set digests](../../../notes/sets/canonical-set-digests.md) and check some of its lemmas on small cases. The bounds count an attacker's queries and allow it unlimited computation.

Run each from this folder with `python3`, which needs numpy, scipy and mpmath. The `.out` file of the same name holds its output. Parameters come from grid searches, and everything is in floating point except the proof of (HC), which uses interval arithmetic.

## Held and advised merges

- `call_floors.py` computes the lower bounds on hash calls for links and unions (Theorems 1 and 2), called `floor` in the output, and the longest advice that Theorem 3 excludes. It proves (HC) at every parameter point that it uses.
- `two_point.py` searches for the exponents of the hypercontractive inequality (HC), and proves it at given parameters. The last column of its output is a control, with an exponent that is too large, and is expected to fail.
- `failure_bounds.py` recomputes, at higher precision, rows of `call_floors.out`: the links, plus the unions and the advice with exact tails.
- `soft_planting.py` checks soft planting (Lemma 4) and the information budget (Lemma 5) by exact enumeration on small random instances. Its last column is a control that skips the refreshing of the oracle, and should be far from zero.

## Blind merges

- `blind_digests.py` computes the digest lengths that are too short for a given number of quantum evaluations. The search that follows those evaluations takes exponential time, and is not counted.
- `exact_truncation.py` recomputes the main rows with the exact share of the overlap that is left when the windows, the superpositions of multisets in Section E of the page, are cut at the capacity. It also sizes the encryption scheme of Theorem 9, and counts the vectors of one size in Theorem 8.
- `toy_sampling.py` checks the sampling identity of Lemma 8 on exact state vectors, and the averaged Grover amplitude of Proposition 5(c). It also prints the capacity that Theorem 7 needs in order to find digest collisions with an assumed shortest-vector solver.

The lines of `blind_digests.out` are labeled as follows. Excluded lengths are given in bits and then in bytes.

| Label | Result | What follows the label |
| --- | --- | --- |
| `exact`, `avg`, `b=1` | Theorem 4(a), (b), (c) | log₂ of the evaluations, then the longest excluded length and its parameters |
| `list`, `weak` | Proposition 5(b), (c) | Bits of advice, then the longest length excluded at 2^127 and 2^126 evaluations respectively |
| `wrong` | Proposition 5(d) | log₂(1/Ω) for a 32-byte digest, then the most bits of advice at 2^126 evaluations |
| `n=2^` | Theorem 4(a) | log₂ of a larger capacity, then the lengths excluded at 2^128 and 2^64 evaluations |
| `l` | Theorem 4(a), and (c) after `sets` | A length in bits, then triples of log₂(1/Ω), log₂ of the evaluations and m |
| `sine` | Theorem 4(d) | Length in bits, m, L and log₂ of the evaluations, then the length in bytes |
| `pke` | Theorem 9 | Length, m, capacity and L, then log₂(1/Ω²) |
| `sets` | Proposition 5(c), on sets and without advice | Length in bits and the windows' parameters at 2^126 evaluations, then the length in bytes |
