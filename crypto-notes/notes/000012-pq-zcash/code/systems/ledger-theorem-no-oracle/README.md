# A ledger theorem with no random oracle in any circuit

These scripts compute the numbers in [the ledger theorem](../../../notes/systems/ledger-theorem-no-oracle.md) and [its supplement](../../../notes/systems/ledger-theorem-extractor.md), and try the arguments on small cases. Run each with `python3 NAME.py` in this folder. Its output is stored in `NAME.out`.

## The bound at our parameters

These scripts find the time at which the bound reaches 1/2, for classical adversaries and ideal oracles. They take the errors of the IOPs and of the aggregate as inputs, with the values assumed in Section 7 and Appendix C of the ledger theorem. The letters L, C and M in their output are the three readings of collision resistance: a level, a success bound, and multi-collisions.

- `bits.py` starts from the formulas for the IOP errors. It prints those errors, the stub sizes and the bits for each parameter set, the least width of ledger strings under each of the two extractors, the term for counter nonces from Section 3(f) of the supplement, and the lower bounds on digest length from Section 6 of the ledger theorem. Its set for 124 bits is the one in Appendix C of [the end-to-end analysis](../../../notes/systems/end-to-end-theorem.md).
- `replay_cost.py` starts from the rounded table in Appendix C of the ledger theorem. It also prints the loss when replays are slower, and the gap between the lower bound on digest length and the length that Theorem 2 asks for. It needs mpmath.
- `limits.py` uses `bits.py` for smaller success probabilities, the loss from guessing the victim, larger caps on spends and the ceiling set by the common terms. It also adds the share of the aggregate to the bytes of a payment.

## Small cases

- `toy_iop.py` is the Reed–Solomon IOP of Appendix A over GF(7), with six columns. The next two scripts use it.
- `column_knowledge.py` tests (CK) and the supplement's (CK+) on sampled oracles. Its last line is a control, with the threshold set too low, and should show failures.
- `replay_extractors.py` runs both rewinding extractors against provers that hold planted collisions. It counts the failures of the first-challenge extractor that neither a filter nor a bad challenge explains, and divides the number of replays by the bound on their expectation. These ratios are sample means, so they can exceed 1 where the bound is tight.
- `hiding.py` compares the honest and simulated views over GF(5), on all of the prover's randomness for 48 choices of challenges. It also checks the rank of the mask at larger sizes, with a wrong shift as a control.
- `exact_games.py` computes the best strategies in the marking game of Proposition 1 and in Lemma 10 of the supplement, and compares them with the bounds. It also tests Lemma 4(ii) on random finders.
- `shake_edges.py` prints outputs of pycryptodome's TurboSHAKE256 at lengths around the block edges, against which [the Lean definition](../../../lean/systems/ledger-theorem-no-oracle/Witness/ShakeEdge.lean) is tested.
