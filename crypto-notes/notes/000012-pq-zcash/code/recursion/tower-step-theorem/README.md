# Tables and small checks for the short tower

These scripts go with Appendices A and B of [A short tower of hash-based proofs](../../../notes/recursion/short-proof-tower.md), and check some of its lemmas on small instances. The page's other scripts are in [short-proof-tower](../short-proof-tower/README.md). Run each script in its own folder. `NAME.out` is the output of `NAME.py`, and the small checks need numpy.

## Bounds

A figure in bits is the base-2 logarithm of the budget at which a bound in the ideal model reaches 1.

- `step_bounds.py` computes the database bounds, the classical sums and the gate counts of the recording table from Lemma 5. A table's parameters are chosen to minimize its gates leaving out the index that online extraction uses to walk down Merkle trees, whose gates are added afterwards.
- `step_table.py` relies on it to tabulate quantum bits for a single gate budget, broken down by price, load, masking, caps and digest width. Its last lines rerun the masked rows with the hiding and abort terms of Theorem 2. The loads come from Section 4 of [the supplement](../../../notes/recursion/short-proof-tower-recording.md). A price is a guess, expressed as a fraction of $g_0$, the textbook gate count of one hash call.

## Checks

- `slice_toys.py` enumerates the coupling of Lemma 1, computes the norm of the look-up step of Lemma 2, and tries the fingerprint of Lemma 6 over GF(16).
- `backward_calls.py` measures the distance between the look-up run and the exact run under backward calls.
- `checks/compressed_runs.py` simulates the look-up runs of Lemma 2 and the pinched runs of Lemma 3 on a few cells with many values each, and compares their distances with Lemmas 2 and 3(b).
- `checks/operator_norms.py` computes the operator norms for a sequence of calls, over all starting states with a bounded database.

## Names in the code

`T`, `C` and `R` are the page's $q$, $c$ and $Q$, where they count steps. A *leaf* is a wallet proof and a *coin* is a challenge. The ladders `leaf`, `seal` and `tower` are depths 1, 2 and 3. A *floor* is the base-2 logarithm of the bound at a budget of $2^{30}$ calls, and *void* marks a vacuous bound.
