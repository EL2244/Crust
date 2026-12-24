# Lean proofs

Lean's kernel checks the main theorems of Appendices [A](../appendices/a-channel.md), [F](../appendices/f-sharing.md), [G](../appendices/g-many-keys.md) and [H](../appendices/h-second-preimages.md) from its three standard axioms. Each claim is stated as a proposition in [Challenge.lean](Challenge.lean) and proved under the same name in [Solution.lean](Solution.lean). The definitions to read are in [Spec/](Spec/), and [Witness/](Witness/) shows that they have content. The theorems are about games and models rather than code.

## Models

**Attackers.** Classical and quantum attackers are the oracle programs of [note 000005](../../000005-pq-voprf/lean/README.md#models), whose files [Oracle.lean](../../000005-pq-voprf/lean/Sylvanite/Spec/Oracle.lean) and [Quantum.lean](../../000005-pq-voprf/lean/Sylvanite/Spec/Quantum.lean) are built here unchanged, with some of its lemmas. A quantum attacker is such a program with a register of finite dimension, on which it may act, measure and query in superposition. A bound on queries holds on every path of the program; time is not counted. That note proves its classical programs and their semantics equal to those of the library VCVio, and proves the same of its bounds on queries for programs with uniform coins. The quantum part is not compared with another library.

**Random functions.** Their inputs are finite types of any size. At the start the game draws the entire table.

**Hash-based signatures.** A member of Appendix G's family is a structure whose fields are its positions, tweaks and shapes, together with conditions 2, 3 and 5. The signer and the verifier are each defined once for all members, with the remaining conditions built into their form. Every key has separate oracles, representing distinct public seeds. There are finitely many keys, messages and tries, and a signature is given by its parts.

**SHRINCS.** [Spec/Shrincs/](Spec/Shrincs/) builds SHRINCS as a member of the family, with its real parameters. There digits, byte strings and the parts of a digest are arithmetic on numbers, which `standard_forms` proves equal to the algorithms of FIPS 205. [Reference.lean](Spec/Shrincs/Reference.lean) gives the signer and verifier on bytes, for messages up to any fixed length. Its stateless mode calls the algorithms of FIPS 205 as [note 000014](../../000014-standards/README.md) defines them, with SHRINCS's parameters and with the key's oracles as hash functions. The stateful mode belongs to no standard of that note; it transcribes [shrincs.py](../scripts/shrincs/shrincs.py).

Tests run these definitions with SHA-256. The verifier returns the listed result on all 166 [test vectors](../scripts/vectors/README.md), and SLH-DSA with the standard's own SHA-256 functions also returns it on the stateless ones. Key generation, the signer and the wire format reproduce the bytes of `shrincs.py` in [eight cases](tools/sign.py), two of them on a sparse tree made for the test.

**Protocols under disabling.** The model of Appendix A is our own, because disabling whole leaves first appears in the proposal. [Cover.lean](Spec/Cover.lean) defines runs, what the adversary can spend, and six rules on the witness that nodes hold for a transaction. They say where it comes from, when it is accepted, kept and evicted, what may outbid it, and that a transaction confirms once one witness for it, and one for each pending ancestor, has been held for $\Delta$ blocks. From these rules the proofs derive the facts about delay that the appendix assumes.

- Nodes may refuse or drop a transaction along with an ancestor, so the three theorems on timing take a party that relies on pending ancestors too (`Ordered`).
- A conflicting spend may outbid a transaction. If nodes evict that spend, an ancestor of it or the child that pays for it, the wait restarts. Nodes may shield PQC witnesses from such spends at chosen heights (`Shields`).
- A child on an output that anyone can spend is a separate transaction, as in [Chain.lean](Witness/Chain.lean).
- Blocks may hold ECC spends for any number of blocks after relay has stopped.
- There is a single chain, with no reorganizations. What the party can sign does not depend on what it has sent, so its stateful keys do not run out.

**The sharing rule.** It is defined on bytes, for any hash with 32-byte values and any signature scheme, with the sighash of BIPs 341 and 342, which is in no standard of note 000014. Scripts are not run: a script is the list of its checks, each on a witness element or on bytes that the script pushes. In [Vectors.lean](Witness/Vectors.lean) the kernel recomputes 15 sighashes, a list hash and a record of [model.py](../scripts/sharing/model.py), from the SHA-256 calls that the model makes. One of the sighashes is from Bitcoin's chain.

## The theorems

| Appendix | Name | Statement |
|---|---|---|
| A | `cover_notice` | $\Delta - 1$ blocks' notice keeps the payout, if nodes do not replace witnesses, the party alone can make the ECC ones, and nodes shield PQC spends |
| | `cover_no_notice` | So does an allowance of $2\Delta - 1$ blocks for pending transactions, if nodes do not replace witnesses and evict ECC spends at the cutoff |
| | `cover_replacement` | Where a PQC witness may replace an ECC one, $n$ blocks' notice and an allowance of $\Delta + k$ suffice for $n + k \ge \Delta - 1$, if the party alone can make the PQC witnesses and nodes shield them |
| | `cover_second_part` | The conditions on preimages, one-time keys and signatures give the second part of the cover condition, for a party that can make its usual witnesses |
| F | `sharing_authorizes` | A check passes on another description with at most the probability that a named forger forges or a named program finds a collision |
| | `sharing_malleability` | Under the [three conditions on malleability](../appendices/f-sharing.md#effects-on-the-rest-of-bitcoin), other valid witnesses show a signature that was not issued, or a collision among the strings hashed |
| G | `many_keys`, `many_keys_quantum` | The theorem for any finite set of keys that meet the five conditions, with the probability that a signer abandons its search added |
| | `shrincs_eps` | For $U$ unpruned SHRINCS keys with the limit $2^{40}$, $2^{-127} \le \varepsilon \le 2^{-127} + U/2^{161}$ |
| | `shrincs_many_keys`, `shrincs_many_keys_quantum` | The two bounds for such keys, with any stateful trees |
| | `shrincs_verifier`, `shrincs_signer`, `shrincs_addresses` | The game's keys, signatures and verifier are those on bytes, accepted signatures have one encoding, and the hashes at distinct positions have distinct addresses |
| H | `dspr_classical`, `dspr_quantum` | The theorem, with $(q+1)/N$, $0.3N$ and $32q^2/N$ |
| | `dspr_bit_form` | Kudinov's advantage equals $\max(0, R - W)$ |
| | `dspr_row_classical`, `dspr_row_quantum` | The conjectured row of Kudinov's Table 6 |
| | `dspr_keys_classical`, `dspr_keys_quantum` | The bounds for DM-DSPR, with $16q^2/N$ |

Appendix H's game refuses any request that breaks the rules. The classical bounds need no hypothesis about seeds or the size of $N$. The quantum proof leaves measurements in place and follows the three steps of the appendix. Its hybrid bound, in [Proof/Quantum/](Proof/Quantum/), holds for any game whose oracle depends on the history.

The following parts of the four appendices have no theorem here, and are argued or computed:

- A: the remark on replaced blocks, and the channel;
- F: the figures for a random oracle, and the effects on soft forks, merging, validation time and size;
- G: the bound on $\varepsilon$ for other schemes, the term for wallet phrases, and the separation of SHA-256's inputs;
- H: the consequences for the SPHINCS+ paper's Conjecture 16, for SM-PRE and for Kudinov's figures.

## Witnesses and broken variants

| File | Theorems | What they show |
|---|---|---|
| [Cover.lean](Witness/Cover.lean) | `premises`, `run_exists`, `run_takes_allowance`, `run_mined_late` | A contract with a penalty meets the hypotheses, runs under disabling exist, one takes all $2\Delta - 1$ blocks, and an ECC spend can be mined after relay has stopped |
| | `short_notice`, `short_allowance`, `short_sum`, `held_spends`, `shared_ecc`, `shared_pqc` | The party loses with one block less, with late eviction, or if another can make the witness |
| | `uncovered`, `revealed_preimage`, `reused_key`, `loose_signature` | It loses if a part of the cover condition fails |
| | `event_needs_secret` | Of two events that each need a secret, the adversary can cause only the one whose secret it holds, and only once it holds it |
| | `held_as_rival` | A PQC witness can be a rival as soon as nodes can hold it |
| [Chain.lean](Witness/Chain.lean) | `premises`, `run_with_child`, `foreign_parent` | A commitment with a fee-paying child meets the hypotheses of `cover_no_notice` and can take $2\Delta - 1$ blocks, and a party that relies on the child of another's ECC spend loses |
| [Rival.lean](Witness/Rival.lean) | `premises`, `outbid_late`, `run_outbid`, `shielded` | With two conflicting exits, a party that has only a PQC witness loses at any notice and can wait $2\Delta - 1$ blocks, unless nodes shield its spend |
| [Sharing.lean](Witness/Sharing.lean) | `forms_pass`, `both_vanish`, `forgery_needed`, `collision_needed`, `refused_counts` | The three forms of a signature argument pass, the bound can be 0 for a check that passes, each term is needed, and a refused request authorizes nothing |
| | `any_key`, `unlisted`, `free_flags`, `whole_tx` | Four weakened rules lose with probability 1 |
| [Malleability.lean](Witness/Malleability.lean) | `conditions_met`, `pushed_reference`, `unused_sighash`, `signed_twice`, `curve_signed_twice`, `second_copy`, `repeated_key` | The conditions hold together, also where a script pushes its reference, and each is needed, the first for SHRINCS and for elliptic-curve signatures. The relay that alters the witnesses uses no forgery and no collision; `toy_apart` gives a hash that meets the premise on collisions. |
| | `leaf_opens`, `one_address`, `shared_key` | A backup leaf can read as a record, yet two coins at one address meet the conditions under every salt and key, and so do two hybrids on one SHRINCS key |
| | `once_per_key` | The first condition lets two keys sign the same description |
| [Reading.lean](Witness/Reading.lean) | `describes_unique`, `presents_unique`, `var_sizes` | A transaction fixes how a check is read, and lengths are encoded as in Bitcoin |
| | `allowed_types`, `parts_samples` | The 21 types of an argument, Taproot's seven with no flag or with one, and how sample witnesses split into annex, leaf version and script |
| [ManyKeys.lean](Witness/ManyKeys.lean) | `shrincs_signs`, `replay_passes`, `reader_wins`, `reuse_forges` | SHRINCS signs, an issued signature verifies, and an attacker that reads the oracles wins. Two signatures of a one-time key give one for any digits above the lower of theirs. |
| [SmallKeys.lean](Witness/SmallKeys.lean) | `sigma_key`, `eps_key` | A second member of the family, with WOTS+C, pruning and a search for the randomizer |
| | `short_digest_falls`, `thief_passes`, `flat_digits_fall`, `unread_falls` | A short stateful digest is forged without a query, and demanded seeds sign. Without the order on digits the verdict ignores the message, and a value that the verifier does not read can be changed. |
| | `eps_one`, `one_request_wins`, `no_request_holds` | The limit matters. At a positive limit $\varepsilon \ge 1/32$, and one stateless signature fits another message with probability at least $2^{-11}$, at any hash length. At limit 0, with long stateful digests, the probability of winning falls with that length. |
| | `requests_refused`, `reuse_digits` | What a key refuses and counts, and three accepted strings of SHRINCS's digits that meet the premise of `reuse_forges` on digits |
| [Shrincs.lean](Witness/Shrincs.lean) | `balanced_live`, `unbalanced_live`, `pruned_sigma`, `eps_figure` | Both shapes of tree sign, pruned keys are members with $\sigma = 2^{-128}$, and $2^{27}$ keys give 127.0 bits |
| | `reads_address`, `reads_secret`, `standard_forms` | The standard's functions F, H, T and PRF read each oracle at its address, and the arithmetic forms are those of FIPS 205 |
| [Bytes.lean](Witness/Bytes.lean) | `addresses`, `fields_bytes`, `echoes`, `bound_bytes`, `gives_up` | On sample values, addresses have the fields of `shrincs.py` and of FIPS 205, the standard's functions read the oracle there, and messages are bound to the roots as in `shrincs.py`. The stateful signer gives up only after all $2^{16}$ counters fail. |
| [Cost.lean](Witness/Cost.lean) | `play_cost`, `qplay_cost` | Verifying a SHRINCS forgery adds at most 2,822 queries |
| [Dspr.lean](Witness/Dspr.lean) | `blind_odds`, `search_wins`, `probe_wins` | Right and wrong claims occur, a search finds every lone target, and a query on the register is counted and reads the game's function |
| | `few_messages`, `late_requests_lose`, `late_targets_lose` | The bound fails with few messages, or without either half of the rule on tweaks |
| | `refusals`, `answers`, `keys_blind`, `keys_cost`, `classical_is_quantum`, `parameters` | What the games refuse, answer and count, that classical attackers are quantum ones, and the premises at 128 bits |

## Building

The folders of notes 000005 and 000014 must sit beside this note. With [elan](https://github.com/leanprover/elan), which fetches Lean 4.34.1:

    lake exe cache get
    lake build
    lake exe vectors    # the tests; the first run compiles Mathlib's code too

In the folder above, `./check.sh one` builds the proof of `dspr_classical`, checks its axioms and replays it in Lean's kernel. `./check.sh full` builds everything and runs the tests and the [shared proof checks](../../../tools/lean/README.md), which cover axioms, loops under the statements ([basis.txt](basis.txt)), the lock on statements, and replay in Lean's kernel, con-leche and nanoda.

`./check.sh mutants` changes the definitions one at a time, and [survivors.txt](survivors.txt) explains the changes that go undetected. Next it sets the proofs aside and changes the definitions in this note that [the test program](Test/Vectors.lean) runs. [survivors-vectors.txt](survivors-vectors.txt) explains the changes that slip past both the vectors and the sample values in [Bytes.lean](Witness/Bytes.lean).
