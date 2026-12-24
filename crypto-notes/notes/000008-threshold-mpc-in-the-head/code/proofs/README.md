# Scripts for the proofs

Each script runs with `python3 NAME.py`. It prints `NAME.out`, and if any of its checks fails it exits with an error. The terms are defined in [SOUNDNESS.md](../../SOUNDNESS.md#terms).

- `constants.py` uses exact arithmetic to compute the min-entropy κ of the value that remains hidden until the message is fixed, together with the constants in every concrete bound; the cost of the birthday search for two messages with a single opening is computed in floating point. It reads from `openings.out` the fraction of challenges whose opening is short enough to go in a signature, and checks its call counts against `hidden_calls.out`.
- `openings.py` gives the exact number of index vectors (choices of hidden leaves) with an opening of at most T_open nodes, the limit each specification sets, and computes the mean work of the signer's search for a grinding counter. The count is cross-checked by enumerating 16 small trees, by sampling, and by running the search. The script uses all cores and needs roughly twenty minutes of CPU time.
- `key_check.py` counts, over GF(16) as a toy field, the roots of the polynomial that presigning uses to detect altered key shares (Proposition 4 of the paper), for every key and every alteration.
- `lemma.py` exhaustively tests Lemma 6 for toy parameters (the recomputation from an opening, and the bijection between the randomness of the unopened leaves and the values it masks), plus two cases that lie outside the lemma and must fail.
- `hidden_calls.py` goes through the ten parameter sets of `../schemes` and, for every one, compares the AES calls on unopened nodes in honest sessions with the expressions in the proofs: how many calls there are, and their keys, input blocks and salt bits.

The bounds for the SDitH sets that grind with AES use the fractions from `openings.py`, as does the sum of the MQOM bounds. The last three scripts check formulas; none of them is part of any proof.
