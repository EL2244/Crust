# A short tower of hash-based proofs

These scripts evaluate the bounds of [A short tower of hash-based proofs](../../../notes/recursion/short-proof-tower.md), and check steps of its proofs on small instances. Those for its appendices are in [tower-step-theorem](../tower-step-theorem/README.md). Run each script in its own folder. `NAME.out` is the output of `NAME.py`, and the checks need numpy and scipy.

## Bounds

A figure in bits is the base-2 logarithm of the budget at which a bound in the ideal model reaches 1. Bits are rounded down, as on the page.

- `level_bits.py` gives the classical and quantum bits of one level, the hiding term of Theorem 2, and the classical sums at depths 1 to 3. It charges the batch's collisions at $3c^2p/4$, except in the line marked `batch level charged c^2 p/2`. Its last lines use the constants of the Lean proofs in `lean/shared`, and give the gaps between the sums of Section 5 and a birthday search.
- `ladder_bits.py` gives the quantum figures of Section 6, from the loads in Section 4 of [the supplement](../../../notes/recursion/short-proof-tower-recording.md) and the page's two prices for a hash call, and shows how they move with the prices, loads, caps and round errors. It uses the module in `code/shared/tower-ladder`.
- `wide_tables.py` sizes the recording tables that the sketch of Proposition 4 uses.
- `scale_terms.py` gives the sizes quoted beside Theorems 1 to 3, Lemma 7, Corollary 1 and Proposition 4: the distance of the recording table, the bound for guessing a bit, the abort terms and the room in the wider modes.

In the code, a *leaf* is a wallet proof and a *coin* is a challenge. A *floor* is the base-2 logarithm of the bound at a budget of $2^{30}$ calls, and *void* marks a bound that exceeds 1 at every budget.

## Checks

These simulate the compressed oracle on a few cells, with random unitaries for the attacker, or enumerate a small case.

- `checks/cell_norms.py` compares the norms (N1) to (N3) and the look-up step of Lemma 2 with their bounds, and enumerates the coupling of Lemma 1.
- `checks/pinched_runs.py N SEED` compares plain and pinched runs on four cells of `N` values (the output is for `3 1` and `4 1`). It tests that a run pinched on repeats stays clean, that steps pinched on walks commute with measuring those walks, and that the weights $b_i$ sum to at most $q$. It also prints distances and amplitudes beside the bounds of Lemmas 3 and 4, but at these sizes those bounds are too large to fail. `../tower-step-theorem/checks/compressed_runs.py` measures the distances of Lemma 3(b) at larger sizes.
- `checks/error_groups.py` and `checks/repeat_groups.py` test that the errors which Lemmas 2 and 3 put in one group are orthogonal.
- `checks/block_identities.py N` tests the operator identities in the proof of Lemma 4(b), and the validity step in the proof of Theorem 1 (the output is for 4, 6 and 8).
- `checks/layout_controls.py` shows the pinched sets growing in layouts that break rule (T1) or (T2).
