# Witnesses of absence that add across epochs

Two scripts for [the page of the same name](../../../notes/sets/additive-exclusion-witnesses.md). Run each with `python3`. Its output is in the `.out` file of the same name.

- `size.py` estimates the witness's size, the owner's download and work, and the validators' state and work, for random nullifiers. It picks the SIS dimension by the core-SVP estimate in `../../shared/lattice_size.py`, and prints the block size. It also sizes the witness for 256-bit seeds and $NT$ notes, and for the multisets of Theorem 2(ii).
- `toy.py` builds honest chains for Theorem 2(iii) and (iv) at toy parameters, as a test of completeness. It checks that the epochs before a note's birth give a short chain to 0. It also checks that a commitment repeated in a later epoch, under a second key, still has a chain after the first copy is spent.
