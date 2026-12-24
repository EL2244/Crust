# When honest provers fail

These scripts compute the probabilities in [When honest provers fail, and how a fresh salt keeps it rare](../../../notes/systems/honest-prover-completeness.md). Run each with `python3 NAME.py` in this folder; `NAME.out` holds its output. `basis_trials.py` takes a few minutes.

- `salted_retries.py` runs the toy prover of Section 1 on SHA-256. It measures the fraction of salts that stop each input, and the cost of finding an input that stops one or two numbered tries.
- `stop_chances.py` adds up the probability that one attempt stops, separately for each prover of Section 3. It uses the counts on the page and the propositions that the page cites. After that it evaluates the searches of Section 4 and the sums of Section 7. It takes every hash to be a random function.
- `wallet_budget.py` finds how likely it is that a wallet prover in the bounded-depth variant (Section 2) uses up its whole budget of nonces. It reports two figures. The first allots the budget one search at a time, and it is the figure in the Section 3 table. The second is the closed form from that same section, and it covers a budget handed over in full at the start.
- `basis_trials.py` evaluates Lemma B's bound and measures how often a random trial results in a basis. It covers uniform challenges, powers of one element, and spans closed under a subfield.
- `signer_window.py` reports the window density of each of the two signers and the failure probability of a capped search (Lemma 2).

`grinding_V.txt` and `grinding_S.txt` each begin with the number of committed columns of a wallet proof. After that come the grinding bits of the searches in order, one per search. They take their counts from Section 4 of [the supplement on graded towers](../../../notes/recursion/graded-proof-towers-proofs.md).
