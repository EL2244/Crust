# Calculations for composing the short block proof

These scripts go with [Composing a short block proof with three back ends](../../../notes/recursion/terminal-proof-joins.md). Run `python3 NAME.py`. The output is stored in `NAME.out`.

- `bit_sums.py` counts the heuristic steps of each block proof in Section 0 and adds up their losses. It also gives the bytes that the suffixes export, and the errors of their rounds.
- `aborts.py` bounds the probability that an honest prover finds no nonce or meets a refused challenge (Section 7), for each parameter set of [the terminal](../../short-proofs/recursive-backend-block-proof). The share of draws that meet a cap on the paths is computed exactly, except for sorted trees, where it is simulated. The script needs numpy and takes about seven minutes on eight cores.

The figures for Theorem B and for failures inside a sorted tree come from [the bounds for the terminal's options](../../short-proofs/terminal-proof-dials).
