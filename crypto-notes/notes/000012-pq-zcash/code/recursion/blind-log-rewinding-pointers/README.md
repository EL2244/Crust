# Blind logs: more votes and hiding terms

These scripts evaluate two bounds from [Refinements of blind-log extraction](../../../notes/recursion/blind-log-rewinding-pointers.md). Run each with `python3 NAME.py`; its output is in `NAME.out`.

- `more_votes.py` computes the bits that Proposition 2 gives when the extractor reads a line until g votes agree, however many values arrive. The figures are for classical attackers and ideal oracles. They assume a collision work factor of 2^255, and the final proof's error from Section 2 of [the main page](../../../notes/recursion/blind-log-rewinding.md).
- `hiding_terms.py` computes the last term of Theorem 3, which pays for the salted digests. It also shows, on one example, how a prover who could choose the shift in such a digest would open it to a second value.

The figures for Proposition 1 and Theorem 2 come from [uniform_directions.py](../blind-log-rewinding/bits/uniform_directions.py).
