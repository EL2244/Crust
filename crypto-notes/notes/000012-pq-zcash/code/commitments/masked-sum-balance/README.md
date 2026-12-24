# Code for masked-sum balance

These programs go with [Checking balance with hashes and masked sums](../../../notes/commitments/masked-sum-balance.md). They need Python with blake3 and sympy. Run each as `python3 NAME.py`; its output is in `NAME.out`.

## Costs

- `gates.py` builds Boolean circuits that count their gates while they run on test inputs. It has carry-save addition, Karatsuba's products for integers and for polynomials over GF(2), and reduction modulo a prime with a quotient that the prover supplies.
- `circuits.py` has the circuits of the six codes, of the sum of committed pads, and of one BLAKE3 and one BLAKE2b compression. Each code's circuit is run on random and extreme inputs, and must accept the right masked value and refuse a wrong one. The vector and reciprocal circuits are also run at small primes on all values that a prover could supply. The column `units` divides AND gates by those of BLAKE3, and `all` does the same for AND and XOR gates together. It takes about two minutes.
- `costs.py` gives the two tables of codes, the bytes and hash calls of both checks, the traffic, and the numbers of queries at which the bounds on balance, salted hiding and preimages reach 1.

Each circuit takes as input a part's net value or, for the multi-asset codes, the assets and amounts of that part's notes. The power code's circuit does not check that the mask is nonzero. That check falls to the validators, who reject a masked value of zero.

## The model

- `model.py` has the codes at profile P1, descriptors, the relations, the consensus rules, honest parties with the lock or a second mask, and committed pads under one digest, as a chain, a tree or a star. Proofs are ideal: one exists only for a statement whose relation holds, and it yields its witness. Outputs are bound under the descriptor, pairwise keys are matched, owners approve every body, and parts have no fee cap. Each rule that the attacks test has a switch.
- `attacks.py` runs honest sessions, and then every attack with all rules on and with each rule off in turn. It checks that an attack wins exactly when one of its own rules is off. It also shows the limits in items 5 to 7 of Proposition 5, and tests Lemma 1 on small codes by trying every mask against a range of imbalances. It takes about a minute.

| Attack | On the page |
|-|-|
| `one_mask_twice`, `different_challenges`, `two_masks_twice`, `one_sum` | Proposition 5, items 1 to 4 |
| `late_mask`, `late_output` | The binding condition |
| `wide_amount`, `negative_amount`, `other_sign`, `other_asset`, `uncounted_terms`, `false_value`, `false_exact_value`, `other_data` | What a part proves |
| `chosen_challenge`, `weak_code`, `no_parts`, `missing_proof`, `twin_parts`, `wide_balance`, `other_public_asset`, `many_terms`, `extra_value`, `zero_masks`, `exact_twice` | What validators check |
| `other_pad`, `dropped_pad`, `wide_amount_with_pads`, `false_value_with_pads`, `extra_value_with_pads`, `one_pad_twice` | Committed pads |
| `extra_entry`, `other_list`, `entry_not_opened`, `entry_misread`, `false_star_sum` | The star form |
| `split_pad`, `shifted_list`, `shifted_tree`, `shifted_star` | Inputs of the hash parse in one way |
