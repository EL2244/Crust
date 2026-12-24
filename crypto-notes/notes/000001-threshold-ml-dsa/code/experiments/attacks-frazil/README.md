# attacks-frazil

This crate runs attacks on the crates of [Frazil](../../frazil), of its variants [on coverings](../../../specs/moulin-on-coverings.md), [for large groups](../../frazil-large) and [for outside signers](../../outside-tables), of [robust Frazil](../../frazil-robust), and of [Serac](../../serac). Each attack removes one protocol rule, breaks one duty of a host or steps outside the security model. Every attack comes with a control run, which makes the same deviation with the rule or duty intact, or with a *good* party in place: an honest one that is not copied and whose bytes do not repeat ([definition](../../../proofs/resets-seeds.md#12-the-game)). Attacks that work only on values and do not run the crates are implemented as the scripts attacks-\*.py and randomness-\*.py in [calc/security](../../calc/security).

## Model

Unless an attack says otherwise, the coordinator is corrupt and the adversary also holds the stored state of f key holders. A *copy* is a fresh process launched from a holder's stored state and fed the same random bytes for its salt, together with the recorded messages. *Key* means that the recovered s1 produces a signature on a new message that the unmodified verifiers accept. Set-ups, key generations and batches are actually executed; each file's header states what is dealt. Counts are the numbers required for recovery by linear algebra or by least squares.

## Running the tests

From code/:

    cargo test -p attacks-frazil                  # about fifteen minutes on four cores
    cargo test -p attacks-frazil -- --ignored     # larger groups and longer plays, one to ten minutes each
    python3 tools/variants.py experiments/attacks-frazil

A test that prints lines checks its output against a file in [plays](plays), and saves that output when PLAY_WRITE=1 is set. In the tables, large-pick and names like it are files in [variants](variants). Each prints the lines from before and after a change to a copied crate.

## Results

Each row of the tables below lists the deviation, what the adversary gains, and the control run in which the attack fails.

### Frazil

| File | Move | Gain | Control |
|-|-|-|-|
| [batch](tests/batch.rs) | one copy or repeated salt in a batch on slots; 3f + 2 - M hits among fewer preparers; all salts repeat | key with no message, after one resumption | no hit; one hit fewer; one good holder |
| | repeated salts under adders; a dropped batch on old bytes | the whole nonce; a spent attempt is free again | new bytes; the batch is still held |
| [keys](tests/keys.rs) | a copy and the cheaters fill a panel of key generation; f + 1 stores of the set-up beside its record | key after 1 to 10 resumptions among 3 to 13; key | a good member; f stores |
| [batch_values](tests/batch_values.rs) | Open of the check, the masks of kits, masked numbers | a nonce after 17 resumptions; key from 5 nonces and 285 lists | no copy; a good member |
| [lists](tests/lists.rs) | one copied signer; an absent holder; f + 1 hits with no cheater | key after T - f resumptions; after 4, 12, 16, 30 and 56 | no copy; f hits; a sealed key; lists-keys-from-the-view |
| | a second signer set; all signers copied; two runs from one snapshot | key from two approved lists; key to anyone from 6 to 14 pairs of signatures | one copy fewer; a good signer; new noise |
| [respond](tests/respond.rs) | Respond at a copy, with the index first | key after T - f resumptions | f - 1 cheaters; no key of the coin |
| [sources](tests/sources.rs) | known own keys on a panel of Commit, at all holders, at a garbler | key after N releases; after 1 or 2; from two lists | the own key hashes the share |
| | new bytes on an old salt; the bytes of Commit repeat; a restored disk; a later read | a quarter of the noise; key after 12 to 16 releases in noise-names-\* | as built; a sound source |
| [duties](tests/duties.rs) | a signer off by a known amount; a changed point of Gamma; another rho; blind writes to a store | refused responses open; multiples of the key; key | no error; the digest or tag of the store |
| | further approvals, bias, spoiled batches and lists, stalls, a lost holder | further signatures, or none | honest runs |
| [reports](tests/reports.rs) | reports of a larger list, a lower degree or a dealt set-up; approvals filed by public key | the adversary signs | the tests of a reader; approvals by kid |
| [stores](tests/stores.rs) | f + 1 shares | key | f shares |
| [coverings](tests/coverings.rs) | stores in no member, with the record of key generation or of round 1 of a move; moves that stop | key, also from rebuilt second keys | pairs; triples inside a member |
| | a zero seed; a torn move at 17 of 25; a short covering; pads of the first set-up | a piece of s1; key after ten passes; key in covering-short and covering-pads | whole stores; the tests on digests and families |
| [coverings_copies](tests/coverings_copies.rs) | copies at degree 3 among nine; a good signer on the line of the cheaters | key after 4 resumptions, or 16 with no cheater; key from a second set | three signers; a good signer off the line |

### Frazil for large groups, for outside signers, and robust Frazil

| File | Move | Gain | Control |
|-|-|-|-|
| [large](tests/large.rs) | fields of digests and parts of the test of a keeper left out; another margin in Pick | refused responses open; key, also in large-pick | all rules |
| [large_seeds](tests/large_seeds.rs) | ML-KEM seeds or stores read later, with the record of key generation or of loads | key from f + 2 seeds | f + 1 seeds |
| [large_notes](tests/large_notes.rs), [large_faults](tests/large_faults.rs) | known sources, so that notes are foreseen; a known flipped bit; a known own key | a chosen key, or the key after 16 or 17 chains; false values pass; also in large-known-notes and large-known-source | hidden sources |
| [large_more](tests/large_more.rs) | stores and strings, a restart on old bytes, a flipped bit in Gamma, spoiled batches; f + 1 cheaters in large-known-key | key; refused responses open; a known public key | f stores; new bytes; no fault |
| [large_blank](tests/large_blank.rs) | a blank ML-KEM key at one line, with no refusal in large-blank | forgery at 5 of 7 and 9 of 13 | the holder's true key; as built |
| [large_salt_clone](tests/large_salt_clone.rs) | a clone that holds a salt after List; a stuck source and a restart in large-stuck | key after one resumption | no salt held; as built |
| [large_given_domain](tests/large_given_domain.rs) | a wire with one flipped lane, given to a second batch as one with equal slots | the verdict shows a bit of a key | no flipped lane |
| [large_own_columns](tests/large_own_columns.rs) | other bytes at the start of a batch at one holder | the list of holders whose messages read their own key | the same bytes |
| [outside_helpers](tests/outside_helpers.rs) | a copied helper in a batch on slots or in key generation; stores of helpers, or of holders with their rows | key with no signer asked | no hit; h helpers; T - 1 holders |
| [outside_signers](tests/outside_signers.rs) | a copied signer; a copy after List; a helper off by one; spoiled runs | key after two approvals; both lock keys; refused responses open | new bytes; a good signer; no error |
| [outside_resets](tests/outside_resets.rs) | a copy with an open salt; snapshots of all signers at three times; a restored disk; a known own key | key with no release; key after one release | the salt dropped; a good signer; new bytes; the own key hashes the share |
| [robust](tests/robust.rs) | a fault in a sketch; a fault in a kept pair key in a dead batch, with no second forming; a cut preface and old timers in robust-\* | key; key; an honest holder is named or left out | as built |
| [robust_copies](tests/robust_copies.rs) | the bytes of a signer or preparer repeat; 2f + 1 preparers resumed twice; f + 1 shares | key after one release; masks of 32 kits for each resumption; key with no message; key | new bytes; one holder or one resumption fewer |
| [robust_accounts](tests/robust_accounts.rs) | the seed of a key for claims; another build at one holder; a letter from elsewhere; descriptions with no test in robust-descriptions | key after 119 requests, or 118 answers; an honest holder is named; places of a free nonce | another seed; one build; as built |

### Serac

| File | Move | Gain | Control |
|-|-|-|-|
| [serac](tests/serac.rs) | copies of signers after the message, in both kinds; two signatures of a copied group; new noise on old salts | key after one resumption, or 4 to 6 replays; key by division; a quarter of the noise | good signers and openers; the sealed form; serac-noise-\* |
| [serac_batches](tests/serac_batches.rs) | replays of key generation; masks of a pool; a copy on slots; the bytes of a dealer | key with no message; 256 of 256 masks | a good member; new salts |
| [serac_lists](tests/serac_lists.rs), [serac_records](tests/serac_records.rs) | short reports, a second dealer, a lasting link key, approvals by public key, a forgotten name; a copied digest in serac-copied-digest | a foreign key passes; key; a signature under the true key | whole reports; records by kid |
| [serac_seals](tests/serac_seals.rs) | seals on the first stage alone, in serac-first-seal | four polynomials of s2 | as built |
| [serac_more](tests/serac_more.rs) | f + 1 stores, a planted form, a changed point of Gamma, another rho, no check of the low part, a second start when sealed; an unchecked u in serac-unchecked-u | key; refused responses open; bounds on c s2; a moved test | f stores; a stored name; all checks |
| [serac_more_open](tests/serac_more_open.rs) | Open of the check; masked numbers on five nonces | a nonce; key | no copy; a good member |
