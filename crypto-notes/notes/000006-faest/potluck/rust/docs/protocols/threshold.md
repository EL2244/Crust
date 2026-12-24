# Keys, presigning and two-round signing

The crate `tf-threshold` implements Potluck, the protocol of the [paper](../../../paper.pdf), in which any `t` of `n` key holders sign, where `2 <= t <= n` and the key holders and any [helpers](#helpers) number at most 32. The sections below specify the protocol in the form the code runs it: its steps, which values are opened and which are stored, and what the caller is obliged to do. The paper contains the proofs.

## Notation

The [note's README](../../../../README.md#how-faest-signs) describes FAEST signing, and this section fixes only the names. A public key is a pair of an input `x` and an output `y` of a one-way function that evaluates AES once, and a signature proves knowledge of the 128-bit secret `k`. The signer expands a random root into a binary tree of seeds with `L` leaves. VOLECommit commits to the leaves and derives from them a secret vector `u` and the public values `c` and `c_mult`. The witness comprises `k` and intermediate values of AES, and `d` is the sum of the witness and `u`. The signer answers the first challenge `chall1` with `u~` and `V~`, and the second challenge `chall2` with the vector `a` of seven QuickSilver coefficients. The signature contains the last six; the verifier recomputes the first.

The last challenge depends on `a`, a counter and the message, which in [FAEST′](../faest-prime.md) none of the earlier challenges includes. It selects `tau` leaves that stay hidden, one per repetition, and the signature reveals about 100 nodes from which every other leaf is derived. The signer increments the counter until it is *admissible*, meaning that the challenge ends in enough zero bits and reveals few enough nodes. The revealed nodes for two different challenges determine `u` and, through `d`, the key `k`.

Values are in `K` = GF(2^128), `+` is XOR, and parties are counted from 0. `mu` is the digest of the public key and the message (two elements of `K`), `lbl` a digest of the scheme and the public key, and `iv_pre` a salt (see [faest-prime.md](../faest-prime.md)). `tagged_hash` hashes a name and a list of fields with SHAKE256; the name and each field are preceded by their length, as eight little-endian bytes.

## Overview

The message plays no part in the FAEST′ computation up to and including `a`. Potluck precomputes this part in an actively secure MPC with abort run by a *committee*. We abstract the MPC as an arithmetic black box (ABB, `Abb` in the code) that accepts secret inputs, samples secret values, computes on them, and reveals a value only when it is *opened*.

After this run, the values that must remain secret are `a` and the nodes of the tree. The ABB Shamir-shares them and opens each share masked by a one-time pad that its holder derives from a short seed. Later, a holder releases its share by sending the pad. Because the shares are opened under these pads, the bulk of a presignature is public and can be stored by an untrusted *coordinator*, and a signer keeps hardly more than its seed.

Signing proceeds in two rounds. Round 1 fixes the message and releases `a`. Each member of the signing quorum adds pairwise masks that vary with the request, and these cancel only if every honest member answers the same request. The last challenge follows from the message and `a`, and round 2 releases the nodes that this challenge selects. Since a second challenge would open the tree twice, a signer cannot accept an unauthenticated `a` from the coordinator. To authenticate it, the ABB prepares for each signer a one-time MAC on `a` and the message digest, and round 1 releases these MACs and `a` as the *ticket*.

There is one condition that a signer cannot enforce locally. A corrupt signer in a 2-of-3 group could complete one presignature with each of the other two, on different messages. The section on [single use](#single-use) shows how a deployment prevents this.

## Keys

The signing key is shared together with a tag: a corrupt holder could input a wrong share to the ABB, and the tag is what lets the ABB detect such an input.

Party `i` holds Shamir shares of degree `t - 1` of `(k, xi, tag)`, at the point `i + 1`. The value `xi` is uniform, and `tag = xi k + xi^3` (theta in the paper).

Each pair of parties also holds a 32-byte pair key `K_ij`, from which the masks of round 1 are derived. Whenever shares are made, each of the two sends the other a fresh part over their private channel, and `K_ij` is the sum of the two parts. It needs the same secrecy as a share.

Shares are obtained by generation, import or splitting.

* Generation (`keygen::generate`, all key holders and helpers). The ABB samples `k` and opens `k[0] k[1]`, the product of its two lowest bits, and resamples until this product is 0, as FAEST requires. If 64 samples are rejected, which has probability 2^-128, it gives up. Otherwise it samples `x`, and opens both `x` and `y`. It then samples `xi` and the polynomials, and opens each share to the party that holds it.
* Import (`keygen::import`). The owner inputs `k`. The ABB opens `k[0] k[1]` and `y`, to be compared with the public key, and continues as in generation.
* Splitting (`keygen::split`). The owner deals the same shares locally, and draws the pair keys itself. It must deliver each share over a private, authenticated channel.

Import stops unless `k[0] k[1]` is 0 and `y` matches. For import and splitting the proofs assume that the owner is never corrupted or, if it is also a key holder, that it is honest until it has erased the key and the values it dealt. The threshold protects nothing until the owner has erased the key and, after splitting, the other parties' shares and the pair keys between them.

After generation or import, each party saves its share durably before it tells the others (`keygen::confirm`). A party may publish the public key, or erase the imported key, only after it has heard from all the others. A party that has not heard from all of them must still keep its share, because a corrupt party can confirm to some parties and not to others.

For its whole life, a key is a v3.0 key or a FAEST′ key for one parameter set. Import, splitting and [resharing](resharing.md) (moving a key to a new sharing) all preserve the scheme. A key already used with one scheme must not be brought in under another, whether the two differ in the variant or in the parameter set. Each stored share holds the scheme, the public key and a name for the sharing, all under a single checksum. Presigning and the signers take these values from the share and from nowhere else.

### Helpers

A sharing may name *helpers*. These are parties that take part in key generation and may take part in presigning, but they receive no share, hold no presignature secrets and never sign. A 2-of-2 key that has one helper can use the three-party backend `rep3`. The number of helpers forms part of the sharing's name and is stored with every share. Resharing is therefore the one way to add a helper; a request can never do it.

The bound of `t - 1` corruptions includes helpers. In 2-of-2 with a helper, a single run of the MPC is enough for the helper and either holder, acting jointly, to learn the key; any two parties in 2-of-3 can do the same. The gain over 2-of-3 is that, within the bound, every signature requires both holders, and that the helper stores nothing that depends on the key.

## Sessions

Before any secret enters the ABB, the parties agree on the run. The caller must supply a new ABB instance for every run (key generation, import, resharing, a batch or a direct signature), which the library does not check, and must drop the instance and its channels after any error. Private, authenticated channels are required for every run of the ABB. They must lead to the intended members, under one list of identities on which all honest parties agree. Anyone who decrypts the traffic of a presigning run, even later, learns the key (see the [deployment requirements](../../README.md#deployment-requirements)).

A request to presign names the committee, the *signer set* `S` of members who will be able to sign, and a batch size. The signer set has at least `t` members, and normally all members except the helpers. The request also names two settings: a [node code](node-sketch.md), which says how the tree is shared (`sketch` is the compact form), and a [round price](fewer-rounds.md), which trades traffic for rounds.

The parties exchange fresh 32-byte nonces. Each party hashes the nonces with the terms of the request, the key's identity, the channels' name (covering the members, the backend and its settings) and a checksum of the source code, and all parties compare the hashes. The exchange takes two rounds, and a party stops unless all hashes equal its own. The checksum is a 64-bit FNV-1a sum of the files' contents, which guards against accidents only. It covers only the sources of this workspace, so a backend kept elsewhere must bind its version to the channels' name as well. A presignature's identifier `sid` is the hash of that value together with its index in the batch.

Each party contributes its own nonce; as a result no `sid` repeats at that party, with no stored state needed to ensure it.

Only key holders and helpers may sit on the committee. A party also rejects any backend that tolerates fewer than `t - 1` corruptions. If parties skipped this check, three members of a 3-of-5 group could run a three-party honest-majority MPC, and two of those three would learn the key from it. The number of corruptions is the one property of the backend that the check examines. The library therefore accepts, among others, the semi-honest and `Clear` backends. Their purpose is testing and measurement. Each of them can lose the key and must never be given a real one. `tfaest` does not offer `Clear`, and the semi-honest level is compiled only under the feature `unchecked` of `tf-mpc`, which the tests and the feature `comparisons` of `tfaest` turn on.

## Presigning

The committee executes the FAEST′ signer inside the ABB as far as the coefficients `a`, after which it shares `a` and the tree among the signers.

### Inputs of a signer

Each `i` in `S` draws a 32-byte seed `kappa_i` and expands it into rows, each an element of `K`, in the following order.

* `delta_i` (9) and `beta_i` (1) are the key of its one-time MAC, on the seven elements of `a` and the two of `mu`.
* `s_i` (`7 + 3|S|`) is the pad for its share of the ticket, which is `a` and three coefficients for each signer's MAC.
* `pad_i` (one per non-root tree node, or per entry of the sketch in the compact form) is the pad for its share of the tree.

Rows `8b` to `8b + 7` are `tagged_hash("tfaest seed PRF", b || kappa_i || lbl || sid || i)`, where `b` is written in four little-endian bytes and `i` in one byte.

### Steps

The ABB takes in all inputs, carries out the non-linear computation and checks `k` against `xi` and `tag` before it opens anything that depends on the key; only [masked wires](fewer-rounds.md) are exempt from this rule. The multiplier `omega` conceals the outcome of a failed check. The mask `p` on `a` allows every multiplication to be completed before `chall2` is available. The table shows the eight steps of the code, and its second column gives the step of Figure 2 in the paper to which each one corresponds.

| Step | Paper | In the ABB | Opened |
| --- | --- | --- | --- |
| S1 | P1 | Signers input their rows; the first `t` of them input Lagrange-weighted key shares | |
| S2 | P3 | Sample `iv_pre` | `iv_pre` |
| S3 | P3 | `<delta_i[0..7), p>` for a fresh `p`; sample the root; VOLECommit; witness; constraints | |
| S4 | P2 | Sample `omega` | `omega (tag + xi k + xi^3)`, which must be 0 |
| S5 | P3 | | leaf commitments, `c`, `c_mult`, `d` |
| S6 | P3 | VOLEHash under `chall1` (linear) | `u~`, `V~` |
| S7 | P3 | The coefficients `a` under `chall2` (linear) | `a + p` |
| S8 | P4 | The ticket `tk` (linear, given `a + p`) | `Share(tk; s_i)`, `Share(nodes; pad_i)` |

The members compute `chall1` and `chall2` in the clear, from the opened values. Before S6 and before S7 they exchange a 32-byte digest of the batch's challenges, in one round each, and stop unless all copies agree.

The comparison defends against a member that miscomputes a challenge because its compiler or processor is faulty. Without the comparison, that member's shares could let `t - 1` corrupt parties compute the key. The defence is effective only if another honest member is free of the same fault, and a fault that occurs after the comparison escapes it.

### Ticket and sharing

The MACs cover `mu`, which is not yet known, so the ABB prepares each as an affine function of `mu = (mu0, mu1)`, given by three coefficients. The ticket `tk` is `a`, followed for each `j` in `S` by the triple `(beta_j + <delta_j[0..7), a>, delta_j[7], delta_j[8])`. If `T` is a vector of this shape, then `T(mu)` leaves the first seven rows as they are and replaces each triple by `T_0 + mu0 T_1 + mu1 T_2`. For the ticket this gives `tk(mu) = (a, (m_j))` with `m_j = beta_j + <delta_j, (a, mu)>`.

For the first `t - 1` members of `S` the pad itself is the share, so nothing is opened for them. `Share(x; pads)` takes the polynomial `P` of degree below `t` for which `P(0) = x` and which equals the pads of those members. It opens the masked share `P(j + 1) + pad_j` for each remaining member `j`.

### Stored values

After the last opening a signer stores its *secret* for the presignature: `(S, t, node code, kappa_i, chall2)`, 95 bytes, and a 16-byte hash of these, `sid` and the source checksum. It checks this hash in both rounds and refuses to answer if the check fails. After a change of the sources that alters their checksum, all stored secrets, used or not, are therefore refused; they should be erased and must never be converted.

The opened values are sent to the coordinator, a party trusted in no respect. Under EM-128f, each of the `|S| - t + 1` masked shares takes 74 kB, or 4.6 kB in compact form. `cargo run --release -p tf-cli --example counts` prints these sizes. Per repetition, the coordinator stores nothing of the leaf commitments but their XOR; it gets the hidden commitments back by re-expanding the opened tree.

## Signing

The coordinator names a presignature `sid` and a quorum `Q` of at least `t` members of `S`, and the `l_i` are the quorum's Lagrange coefficients.

* R1 is a signer's consent. In both rounds the signer computes `mu` itself, from the message and the public key in its share. The signer refuses unless `Q` is a subset of the `S` in its stored secret, has at least `t` members and includes the signer itself, and it refuses if its record for `sid` holds another digest. Otherwise it durably records `mu` for `sid`, in one atomic step with that test, and sends its weighted ticket pad `l_i s_i(mu)` plus, for each other `j` in `Q`, the pairwise mask `tagged_hash("tfaest pair PRF", K_ij, lbl, {i, j}, sid, Q, mu)`. A mask consists of the first `7 + |S|` elements of the hash's output, a separate one for each row of the answer, and `{i, j}` is written in increasing order.
* The coordinator adds the answers and the weighted masked shares to get `tk(mu)`, and sends `(a, m_i)` to signer `i`.
* In R2 the signer checks its MAC, and stops unless `m_i = beta_i + <delta_i, (a, mu)>`. It finds the first admissible counter from its own `chall2` and `mu`, and sends its pads `pad_i` for the revealed nodes (in the compact form, a [linear function](node-sketch.md#definition) of its pads). R2 modifies no state, and any member of `S` can carry it out.
* The coordinator interpolates those nodes from `t` answers, assembles the signature and runs the ordinary verifier.

The signature coincides with the single signer's on the same root and `iv_pre`, down to the last byte. Channels need not be private or authenticated for unforgeability to hold, though whoever can cause signers to answer can waste presignatures. Whether the coordinator may, after a missing or wrong answer, retry the same presignature and message with another `Q` is up to the rule for single use.

Signing via a separate coordinator costs two round trips. The variant `potluck::sign`, measured by `tools/bench.py`, has each member of `Q` act as its own coordinator and send every message to all other members. Signing then takes two one-way rounds. In that variant, every member needs the message, `sid`, `Q` and the opened values from the start.

## Single use

A request `(sid, Q, mu)` is complete once every honest member of `Q` has answered R1 for it. The key is lost unless all complete requests for one `sid` have the same `mu`.

The library leaves this condition, *single use*, unenforced, and nothing in it relies on how the condition is enforced. Signers are therefore free to choose a rule after presigning. `tfaest` comes with three example rules: rules (c), (b) and (a) of the paper. No communication is needed for the first two.

| Rule | Honest signers accept only | Possible signers |
| --- | --- | --- |
| `overlap` | quorums with `2 \|Q\| >= \|S\| + t` | any `ceil((\|S\| + t) / 2)`, with any presignature |
| `allot` | the `Q` to which the `sid` was allotted | any `t`, with the presignatures allotted to them |
| `external` | the message assigned to the `sid` by a log or counter | any `t`, with any presignature |

For each `sid`, one rule must be settled before the first R1, and each signer must apply it itself. All honest signers must apply the same rule, with the same allotted `Q` or assigned message, and neither the rule nor the assignment may be changed, pruned or rolled back while any honest member of `S` holds its seed. A signer must answer for the `sid`, `Q` and message (`Order`) that it checked, and never for values read from the opened data.

An attempt that seems to have failed is complete if its silent members are corrupt, so a `sid` is never reassigned. Even if a signer has no record for a `sid`, the `sid` may have been used by a quorum that did not include that signer.

Under `allot`, a retry with another `Q` must not be allowed: the new members of that `Q` cannot tell that the message is the same, and the key is lost. A corrupt party that sends its nonce last can also steer the `sid`s of small batches so that an honest quorum is allotted no presignatures.

Under `external`, the log must withstand the coordinator and `t - 1` corrupt signers, which crash-tolerant consensus among the signers does not.

The cost of the log is left out of the measurements under `external`.

## One-time state

The caller supplies a `Store` to hold the signers' secrets. The documentation of `Store` spells out the full contract. R1 waits for the store to write the digest `mu` beside the secret before it answers. One of the [deployment requirements](../../README.md#deployment-requirements) is that this *record* never be undone, whether by a crash, a restored backup or a second copy of the store. A record must not be discarded while its seed is kept, and backups must never hold seeds.

A stored secret must be guarded as carefully as a key share. It includes the signer's seed. The key can be computed from any `t` seeds of one presignature plus its opened values, even after the presignature has been used or the key has been reshared. The seed is erased if presigning fails at this signer before it is stored. In every other case, even when the run failed elsewhere, the seed is kept in the store to allow a failed attempt to be repeated. Every member of the signer set, in the quorum or not, must erase the seed as soon as it is no longer needed, and on any resharing of the key.

## Snapshots

A party that runs twice on the same secret randomness can be sent the same messages with one change, and the difference between its answers gives away its share. That is why a party resumed from a snapshot is reckoned among the `t - 1` corruptions.

A snapshot taken before the run carries the risk that the system's generator repeats. `os_random` partly counters this by adding to each draw a SHAKE256 hash of the time in nanoseconds and of a second draw. A good generator leaves the sum uniform, and no extra assumption is made. For the countermeasure to help, the clock must read differently after the resume and the generator's state must be secret. A normal resume may restore the clock too. In that event only timing jitter is left. The countermeasure therefore gives no cryptographic margin.

A snapshot taken mid-run already has the seeds and the channels' secrets in memory. The code has no protection here, and the deployment must not let the resume happen.

## Direct signing for FAEST v3

Because the v3 IV depends on the message, the tree cannot be precomputed, and the entire signer runs in the ABB after the message is known.

In `v3::sign` the committee agrees on `mu` as part of the session. It runs the presigning steps S1 to S6 with `mu` substituted for `lbl` and the key shares as the only inputs. The ABB then opens `a`. Each party finds the first admissible counter, the members compare the last challenge as they did the first two, and the ABB opens the revealed nodes.

The result is the v3 signature of a single signer whose root and `iv_pre` are uniform instead of derived by `H_3`. The reduction to v3 bridges this difference with `H_3` as a PRF under a 128-bit key, once per run, which leaves no bound after 2^64 runs. With `H_3` as a random oracle the paper avoids that loss against classical adversaries, and against quantum ones counts only the runs on one message. All opened values can be derived from it, apart from masked wires and a failed key check, which are uniform.

Direct signing keeps no one-time state on disk and needs no single-use rule, although no run may ever be resumed from a copy of memory (see [Snapshots](#snapshots)). Every committee member, helpers among them, must be online and know the message. The committee needs only `t` key holders, so where helpers fill the other places, `t - 1` corrupt holders need only one honest holder to take part. A corrupt member can end up with the signature while the rest abort. `tfaest sign-v3` runs as a standalone command, without a server or policy program, and logs no signing requests.

## Assumptions and error terms

The protocol assumes:

* at most `t - 1` static corruptions, key holders and helpers counted together;
* [single use](#single-use) of every presignature;
* channels and a new ABB instance for each run, as under [Sessions](#sessions);
* an ABB that is secure with abort, whose aborts do not depend on secrets, and in which inputs cannot be copied (a copied mask would cancel the original);
* unforgeability of a single FAEST′ signer whose presignatures the forger sees before it chooses the message (of FAEST v3 for direct signing);
* SHAKE256 as a PRF under many 32-byte keys (one per signer and presignature, one per pair of holders) and as a collision-resistant hash for names, and SHAKE128 with 32 bytes of output as a collision-resistant hash for `mu` and `lbl`;
* good system randomness that never repeats, and one-time state that is never rolled back;
* signers that compute without faults, and answer round 2 exactly as the presigning code would (the same challenge, node list, node code and pad layout).

In addition to the error of the ABB:

* a wrong key share passes the key check (S4) with probability at most 3 / 2^128 per run;
* a wrong `a` or `mu` passes the MAC check (R2) with probability 2^-128 per attempt;
* a repeated nonce adds its probability, and a collision of two `sid`s the advantage in finding it;
* an adversary who aborts key generation after seeing the public key gains a factor equal to the number of attempts.

Aborts are not identifiable. Any presignature can be wasted by the coordinator. The coordinator has no way to identify the sender of a wrong answer in R1 other than trying other quorums. In R2, Reed–Solomon decoding of `t + 2e` answers would correct up to `e` wrong ones; the code does not do this.

## Differences from the paper's Figure 2

In the code, options O1 and O2 from the section "Optimisations" of the paper's appendices are always enabled, and O3 is enabled on request. Leaving aside the comparison of challenges and the longer stored secret described above, the code departs from the figure in the points below.

1. A whole batch goes through one ABB instance, one key check and one witness computation.
2. `iv_pre` is opened before the key check, and before the root and `omega` are sampled.
3. Key generation does not fix the committees. The library accepts any committee of key holders and helpers, with at least `t` key holders, whose ABB tolerates `t - 1` corruptions.
4. A party does not keep a list of the sids that it has seen, since its own nonce makes every one of them new.

Items 1, 2 and 4 are allowed by the paper, through its model of the protocol and its lemma on the key check. The differences that bear on the proofs are listed in the paper's section "The code and the proofs".

## Safeguards and tests

Every row of the table pairs a mistake that loses the key or allows a forgery with the safeguard against it and the test that covers it. An adaptation of the code should preserve all of them.

| Mistake | Prevented by | Test |
| --- | --- | --- |
| A presignature is used twice, or its record is replaced after a failure | `Store::bind` | `a_signer_consents_to_one_message_only`, `tests::store` |
| Two quorums sign different messages | A rule set by the caller | `splitting_the_signers_never_opens_a_presignature_twice`, `without_a_rule_one_corrupt_signer_opens_the_tree_twice`, `the_public_part_cannot_redirect_an_assignment` |
| Round 2 is rerun after an upgrade, or on an altered `chall2`, and opens the tree at a different position | Hash of the stored secret | `a_used_ticket_is_refused_if_the_record_is_altered_or_from_other_sources` |
| A corrupt signer from outside the quorum replaces a member | Pairwise masks | `a_corrupt_signer_cannot_replace_a_member_of_the_assigned_quorum`, `pairwise_masks_are_never_reused` |
| Someone outside a pair can compute its masks | Fresh pair keys | `every_pair_of_every_sharing_has_its_own_key`, `round_1_is_padded_and_masked_exactly_as_specified` |
| The same `p` occurs twice in a batch | Coins of the ABB | `each_proof_of_a_batch_is_opened_under_its_own_mask` |
| A `sid` or a mask seed occurs twice | The party's own nonce; a fresh seed | `sids_and_masks_are_fresh_in_every_run`, `every_signer_draws_a_new_seed_in_every_run` |
| Masks lack a salt | Input to the PRF | `masks_are_salted_with_the_key_session_signer_and_position` |
| The coordinator chooses the counter | No input for it | `the_signature_is_the_single_signers_on_the_same_coins` |
| A party chooses `iv_pre`, or knows the extra mask bits `u_hi` | Coins of the ABB | the same test |
| The coordinator alters `a`, or reuses a ticket for another message | One-time MAC | `no_part_of_a_ticket_can_be_changed` |
| `a` becomes known before the message is fixed | Pairwise masks | `the_proof_stays_hidden_unless_the_whole_quorum_answers_the_same_request` |
| A member miscomputes a challenge | Comparison of digests | `nothing_more_is_opened_if_a_member_has_another_challenge` |
| The ABB runs on a shifted key, or the key check is unmasked | S4 | `a_shifted_key_share_fails_a_masked_check_before_the_commitment_is_opened` |
| An input is chosen after an opening | S1 comes first | `all_inputs_come_first_and_only_the_defined_outputs_are_opened` |
| A value is opened before the products are verified | `Abb::open` | the fault-injection tests of each backend |
| The ABB proves a statement about a wrong public key | The share and the `sid` include the public key | `key_files_round_trip_and_reject_damage`, `parties_with_different_public_keys_never_reach_the_box` |
| Too few signers, or an ABB tolerating too few corruptions | Refused | `invalid_requests_are_refused`, `the_key_never_enters_a_box_weaker_than_its_threshold` |
| One key is used under two variants | The share includes the scheme | `a_key_is_used_with_one_variant_only`, `tests::v3` |
| A stored secret is used with another sharing of the key | Each store names its own share | `a_store_opens_only_once_and_only_for_its_own_share` |

