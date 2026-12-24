# Aggregating wallet proofs that encrypt their own witnesses

These files prove four pieces of the classical argument on [the page of this name](../../../notes/recursion/registered-escrow-leaves.md): the two-challenge proof, the step from a failed decryption to a collision, registration, and rewinding. Each piece has its own model, and the page composes them on paper. The block proof, Lemmas 8(b) and 10(b), privacy of the compiled proof and the quantum theorem are proved on paper.

## The two-challenge proof (Sections A and B)

These names are in the namespace `BinaryTwoChallenge`. The structure `IOP` is the protocol for any rows and fields, and `inst` gives it the lanes, masks and quotient rows of Section B. A gate is a polynomial of degree at most 2 in a lane's wires and public values, and it must vanish. The public values are any function of the class and the rows that carry v.

| Result | Theorems |
| --- | --- |
| Lemma 2: the list bound, and strata | `johnson`, `IOP.list_boundV`, `strata` |
| Packing bit equations with a basis | `batched_iff`, `batched_deg` |
| The gates of Section B, with constants and a switch on v, are gates of the model | `switched_gates`, `switched_deg` |
| Completeness | `honest`, `lag_span`, `pw_eval`, `IOP.complete` |
| Theorem B1, with the count of Fact M as a hypothesis | `soundness_page`, from `IOP.soundness_pub_prob` |
| Both challenges: acceptance without a satisfying tuple has probability at most e₁ + e₂ | `IOP.accept_bound` |
| Theorem B1 with tensor challenges in place of powers, where an integer certificate replaces the hypothesis | `IOP.soundness_pub_tensor` |
| Theorem B2 at exactly t' distinct nonzero points, for the protocol's challenges (r of full degree, γ ≠ 0): the low wire values, the opened main rows and g are uniform, the checks determine the rest, and so two satisfying assignments with the same public data give equal distributions | `IOP.Honest.free`, `IOP.determined`, `equal_views_inst` |
| The view of Theorem B2 holds all that the checks read | `IOP.view_checks` |
| Lemma 3, as uniqueness: two responses at non-conjugate points of full degree fix a key column | `two_point_unique_inst` |
| For r not a lane's label, the first two conditions of family (T) of Section D hold exactly for Z(r) and the Lagrange values | `lagrange_table_forced` |

`fields_exist` builds the tower of fields, with 2^127 points of degree 8. For the first set of Section I, `first_set` checks the conditions on the agreement, the list bound of 487 and both errors. `first_set_tensor` is the tensor form for that set, with an error below 2^-108, from the certificate `first_set_cert` and an indexing of the rows (`index_exists`). `honest_exists` gives honest provers of these sizes with different lanes and the same public data, for trivial gates. `first_set_closed` and `equal_views_closed` meet all hypotheses of the tensor form and of Theorem B2 at these sizes, for a toy relation with one glue constraint, whose gates read a constant that differs between lanes and multiply v by a switch. No gates with the public values alone on the right side describe this relation (`toy_not_additive`).

The gates of the compiled payment are not written in Lean; [a program](../../../code/shared/escrow-ledger-seal/form.out) checks that they have the form of Section B. The weights of the glue are the powers of θ, so the theorems do not cover the prototype's verifier, which uses other weights (Section J). The model also allows rows that are disclosed whole (`disc`). The page's protocol has none.

## Encrypted witnesses and registration (Sections C and E)

A wallet encrypts its witness under its own key, which the protocol gives to nobody else. The reduction reads that key from the wallet's oracle queries. The word "escrow" in the Lean names refers to this.

In the namespace `RegisteredEscrow`, `act_refuted` and `path_from_key` are the two cases of Lemma 4, the second for any predicate Ok that includes the path. `named_collision` applies them to a chain of activations, renewals and payments, with one stored key for each entry. Take the first part that is not Good (`good_ord` spells this out for payments and renewals), and suppose that its registration, if it has one, has a good index. Then any string with Ok gives a collision between the hash inputs that the string gives and those that the main line holds. Both sets are finite if the query log and the part's set of unopened indices are (`inputs_finite`), and stored keys come from the query log alone (`no_log`). `Example.all_good` is a chain with the trees of Section C and a symbolic hash that never collides.

`RegistrationBound.regGood` is the classical bound of Lemma 5 on registrations with no good index, over a uniformly random function. `e_reg` counts the challenges that hit a given set, and `regGood_page` joins the two for 4,096 secrets and values of 256 bits. `e_reg_num` and `e_reg_num'` evaluate the error for the two settings of Section I. A cheater who guesses the challenge wins the game (`bad_of_guess`).

The prototype digests its table in two levels, and the namespace `RegistrationBound.TwoLevels` holds the bound for that form. With n chunks the collision term grows n times (`regGood`). `regGood_prototype` takes eight chunks of 512 entries, with secrets and context strings from any finite sets and any hash of the secrets, and `prototype_num` evaluates it. In `bad_closed`, a cheater who queries every index wins against a constant oracle at these sizes.

## Rewinding (Section E)

These names are in the namespace `Fork`. The model is a finite probability space of runs, from [a shared folder](../../shared/rerun-probability/). `vis s` says that a run passes through the fork `s`, and `use` gives the fork that it names. A rerun is a sample conditioned on `vis s`, and `advMany` draws its reruns from those that name `s`, the page's useful continuations.

| Result | Theorems |
| --- | --- |
| Lemma 8(a) summed over the cells, and the table of a tree | `two_run`, `tree_two_run` |
| Lemma 9 | `fork_deviation` |
| Lemma 10(a), before the work factor is put in | `digest_many` |
| Theorem E1 for one digest and one tree, with the first expression in Tr, K ≥ 16 and B(p₀) < p₀ | `named_part` |
| The same with K = 1 | `named_part_one` |

`adv1` and `advMany` are the success probabilities of the finders that rewind once and many times. The theorems take as hypotheses (collected in `Hyp` for `named_part`) bounds on them, the errors of the two challenges, the list bound, and the conclusion of Theorem B1 for runs that agree with the table. Lean does not derive these from the theorems above. The bound on the mean number of reruns is `total_cost`, in the shared folder.

At the values of the first set and time 2^100, the bound is below 0.4 (`firstB_lt`). `named_part_witness` proves `Hyp` and B(1) < 1 at these values, for a tree of one node and a prover that wins on two challenges, with each of 128 openings of its digest, and `named_part_closed` applies the theorem to this toy, whose hypotheses hold even when the error for lucky positions is zero. `one_rewind_example` evaluates `adv1` where the square root in Lemma 9 is needed, and `advMany_zero` says that the other finder needs K + 1 preimages. Honest openings are valid in the model of trees (`Shape.valid_of_tree`).
