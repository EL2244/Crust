# attacks-stateless

This folder collects attacks on [the stateless signer for four parties](../../nunatak-stateless). They run against its crate with parameters at full size, both as built and with one rule removed or one fault injected. [The specification](../../../specs/nunatak-stateless.md) defines the rules. The proofs of [signing](../../../proofs/stateless-four.md) and of [key generation](../../../proofs/stateless-keygen.md) say what each rule prevents. One file mounts replay attacks on [Rime](../../rime) with hashed nonces, as an illustration of [the bound on such signers](../../../security/randomness-stateless.md#a-lower-bound-without-an-honest-majority). The scripts attacks-stateless-\*.py and randomness-stateless-\*.py in [calc/security](../../calc/security) run versions for more parties and for resharing.

## Threat model

The adversary controls the coordinator and the network, and also corrupts one party unless a row says otherwise. It reads the state of an honest party only through the event that an attack names. A forgery is a signature that unmodified verifiers accept on a message that no party approved. "Both keys" means the group key plus the identity key of an honest party.

## Running the attacks

From the `code` directory:

```
cargo test -p attacks-stateless
python3 tools/variants.py experiments/attacks-stateless
```

The first command runs every attack on the crate as built and finishes in five to eight minutes.

The second command takes an hour or so. It applies each file in variants/ to a copy of the crate, runs that variant's attacks before and after the change, and compares both results with the saved output.

A variant that injects a fault leaves all rules in place unless its first line names one to drop. The control for a dropped rule under faults is accordingly the lower half of the output of the variant that injects the faults and keeps all rules, such as identity-faults. A row that leaves the column for the change empty is a limit that holds with all rules in place.

## Results

### Signing

| Move | As built | With the change | Variants, or test |
|-|-|-|-|
| a bit of c~ flips at E2 | no forgery | forgeries 4 of 4, with no search for the wrong c | signing-fault-challenge |
| faults in c~ with no corrupt party | nothing | one: a refusal, and two texts under one pad; 24 show a piece of s2; 72 at one party and 24 at another forge, with t | signing-fault-challenge |
| a bit of an index flips at E2 | no forgery | the 3 top bits of 20 forge, 17 are refused; bit 16 at a known place forges at the second fault | signing-fault-index |
| a bit of a label flips | no forgery | forgeries 4 of 4; a label that names the next nonce forges in one session | signing-fault-label |
| a product with c is skipped | no forgery | on the shown piece of psi' or psi a forgery; on one polynomial of an added piece 1 of 12 | signing-fault-product |
| one bit of a part of psi' flips | no forgery | 35 of 70,656 places forge (4 of 4 played), 0 of 8 by chance, none in the shown piece | signing-fault-bit |
| the honest party is computed twice | no forgery | each passing fault is caught, each lasting one forges | signing-fault-challenge, -index, -label, -product, -memory |
| a bit flips in a store | the load is refused | digest dropped: forgeries on 2 of 40 messages, also computed twice | signing-store-digest |
| a bit flips in decoded keys | no forgery | forgeries on 2 of 40 messages | signing-fault-memory |
| unequal builds | no forgery | a forgery on the first message at the end of the window of (T1) | signing-unequal-builds |
| a writer sees each load | 4,534 loads read a seed, and a forgery; a host that stops allows one load |  | signing-stores.rs |
| a second version on one key | 1 valid signature | 2; one old copy is refused; stored reports of the old version fail 2 triples | signing-version-two |
| another sampler for chi | no solution | 171 attempts give the piece of s2, 143 give s1 with t | signing-version-sampler |
| wider masks on old keys | no forgery | old tag: forgeries on 2 of 40 messages; new tag: none | signing-version-widths |
| K' reads the nonce alone | refused (Tag) | 256 pairs give chi_p, then a forgery | signing-tag-mask |
| a second dealing | another seed: 2 valid signatures; the same seed: 1, and an old and a new state forge |  | signing-dealings.rs |
| a kept seed and one signature | a forgery; none from another seed |  | signing-dealings.rs |
| one seed for two keys | no forgery | tr dropped: parties 0 to 2 forge under each key | signing-dealing-tr |
| the dealer's bytes repeat over two jobs, or are known at an import | one key on two lists and a forgery; holders 0 to 2 forge with no signature; neither with the bytes hashed with list and key |  | signing-seeds.rs |
| false keys come first | they load, and nobody signs while the cheater withholds |  | signing-dealings.rs |
| two stored states | each signature ahead (3 of 3), and 432 other valid values up to a chosen first byte; none from one state |  | states.rs |
| one fact a session | 2 sessions become 3, one failed triple | rule of progress alone: 10 to 26, none failed; only the test on unlike reports dropped: 7, one failed | signing-progress-alone, signing-progress-unlike |
| true service until the last step | 5 sessions become 16 (8 beside a silent party), three failed triples |  | signing-progress.rs |
| late answers, replays, three reports | 19 ticks become 1,881, 3,564 and 3,861, no failed triple; a fourth report or one on a member fails it |  | signing-progress.rs |
| bytes for stamps that leak or repeat | 5 kept refusals fail the honest triple 5 times; none under other bytes |  | signing-progress.rs |
| 4,095 false cookies in one request | refused (Fact) | skipped: the request reaches the MAC on masks | signing-facts-skipped |
| false reports in an honest name | one failed triple for each party; no signature if they go on beside a silent party |  | signing-progress.rs |

### Key generation

| Move | As built | With the change | Variants, or test |
|-|-|-|-|
| items for another party | 0 of 6 open | 6 of 6 open, forgery with no corrupt party | keygen-item-names |
| a list of the cheater alone | refused | three honest commits, forgery | keygen-one-dealer |
| a copied key in a second hello | nothing opens | 2 of 2 hidden contributions, forgery (coins alone: equal ciphertexts, nothing opens) | keygen-coins-and-pad, keygen-coins-alone |
| the key of another place in a hello | nothing dealt | 2 of 2 hidden contributions, forgery | keygen-own-place |
| a complaint on an item for another party | nobody named, 15 rounds | dealer 0 named, no end in 201 rounds | keygen-judge |
| false squares, then the cubes | refused | forgery by the coordinator alone | keygen-check-before-cubes |
| a second commit on another o1 | refused | forgery, and a key of the coordinator under three final signatures | keygen-state-with-o1 |
| a missing part: forged check, key tags of a late party | refused, no set sent | both forge | keygen-key-of-zeros |
| another o1 during step 9 | nothing | forgery | keygen-race-on-the-check |
| roots in the request | refused | 4 of 9 values left after one root, 1 after two, forgery | keygen-roots |
| a repair on false replies | refused | false share, the cheater's key under two final signatures | keygen-repair-finals |
| a mark on a second table; a byte from a newer seed; dealers in another order | Missing, Missing, refused | forgery each | keygen-stored-bytes, keygen-own-bytes, keygen-order-of-dealers |
| two lists past step 9 | second list refused | two ready keys beside a noted loss; two rho with no loss; two t with no commits kept | keygen-gate-untested-loss, keygen-gate-untested, keygen-gate-removed |
| two lists and a restart | second list refused | two ready keys beside a noted loss or with no write read back; two rho otherwise | keygen-restart-mark-loss, keygen-restart-writes, keygen-restart-mark |
| a mark replaced | second list refused | two values of rho | keygen-mark-replaced |
| copy, older image, purpose used twice, race on the mark, copy that draws anew | two ready keys; a second key; two rho (two t with a second race); the copy holds the pair keys |  | keygen-limits-lists |
| takeover after the key was seen | 15 rounds | no end in 201 | keygen-commits-in-memory |
| a member makes a mark (three moves) | 12 to 15 rounds | no end in 201 | keygen-unnamed-certificate |
| a restart beside a late mark | 18 rounds | no end in 201 | keygen-unwritten-certificate |
| views that drop | 16 and 18 rounds | no end in 804 | keygen-single-steps |
| late requests after a restart | 18 rounds | no end in 804 (26 if the steps come again after any refusal but a timeout) | keygen-single-steps-and-parts, keygen-single-steps-any-refusal |
| another o1 before the proof | nobody named | party 1 named, no end in 201 | keygen-unnamed-view |
| replaced coordinator, and three stalls after a takeover | no end in 201 |  | keygen-limits-stalls |
| the key is read, and a choice among keys | rho by one party, rho and t by two; 4 of 4 chosen keys after 22 and 25 purposes |  | keygen-limits-choice |
| a giver lies in key tags | 0 of 40, 0 of 8 fail | 7 of 40, 8 of 8 fail | keygen-fixed-giver |

### Changing pair keys, layouts and races

| Move | As built | With the change | Variants, or test |
|-|-|-|-|
| one ciphertext under two pair keys, slot without name and MAC | 0 of 2,560 indices, no forgery | 2,560 of 2,560, forgery from two releases | pairs-slots |
| the same, name alone dropped (no MAC in either run), and MAC alone dropped (no name in either run) | no equal view | forgery | pairs-slots-name, pairs-slots-mac |
| a cached session outlives a pair key | no equation | three pairs of runs read 1,280 of 1,280; two pairs with no copy give a forgery | pairs-cache |
| the cache is kept, salt from the named key | equal ciphertexts | forgery with the salt from the start | pairs-cache-salt |
| a second process on one store | refused (Link) | forgery | pairs-cache-second |
| ST_1 of the proof of E1 from the pair key of D and E1 | no equation | 1,280 of 1,280 under three keys; forgery under two keys beside two releases | pairs-stream |
| the MAC on the top masks of E2 from that key | 0 of 18,671 carries | 18,671 of 18,671, forgery from eight releases | pairs-mac |
| the masks K' of tags from that key | 0 of 2,592 values | 2,107 of 2,592, the piece of s2, forgery | pairs-masks |
| two layouts of a forward | nothing | hidden seed, forgery | pairs-layouts-forward |
| two layouts of a set of key tags | 0 of 11 polynomials | 11 of 11, forgery | pairs-layouts-tags |
| a second run of part B on a changed engine | nothing | forgery by the coordinator alone | pairs-layouts-engine |
| two layouts of the points of R1 (a model, both forms in one test) | 0 of 20,480 values | 20,464 of 20,480, forgery by the network | pairs-layouts-r1 |
| a set with one block under another pad, test of range | 0 of 4,000 at 24 bits | 445 of 4,000 at 23 bits | pairs-race-range |
| a new part lands while a giver makes a set | 0 of 400 false sets | 42 of 400; 0 of 8 signed under this dealer; 26,390 of 52,992 bits from 264 tags | pairs-race |
| a new part lands while a prover reads a set | 0 of 100 | 13 of 100; 0 of 8 signed | pairs-race-prover |
| two sets of a corrupt giver under one name | refused (Link) | two tags under one pad, whose XOR the giver forms from c | pairs-sets |

### Identity keys, complaints and disks; Rime

| Move | As built | With the change | Variants, or test |
|-|-|-|-|
| a bit of rho flips in the stored secret, and 21 requests come again | no start | encoded key and no test under the identity key: 16 of 16 flips give both keys; with the test no signature leaves | identity-encoded-key-no-verify, identity-encoded-key |
| 32 bytes of the stored secret become zeros | no start | encoded key: both keys from one request | identity-encoded-key |
| K is zero in one run; rho flips in one run | nothing | refused; both keys with the comparison dropped (K), or with both tests dropped (rho) | identity-faults, identity-faults-one-run, identity-faults-neither |
| K is zero in both runs, or beside a fault in the comparison; 256 faults on chosen bits of K or of the seed | nothing | both keys, with all rules kept | identity-faults |
| 31 bytes of the seed are overwritten, 32 times | nothing | refused; both keys with the test under the identity key dropped | identity-faults, identity-faults-no-verify |
| a bit flips in the digest | nothing | a valid signature on other bytes and on another nonce; the disk that stores it is refused | identity-faults |
| a blind writer of the secret sees each start; a blind writer of a head | both keys after 4,117 writes; the group's key after one write |  | identity.rs, identity_complaints.rs |
| a flip in an item at its sender or receiver, another order of sets, a KEM seed of zeros, a flip in the number of a receiver | nothing | the group's key each time; a test of each item before it leaves stops the first alone | identity-item-faults, identity-item-faults-checked |
| a dealer deals again under a new table | no complaint | a complaint and the key | identity-listed-table |
| a blank identity key in the purpose (zeros, bytes of 255, a seed before zeros) | purpose refused | the group's key each time; none with the key of an absent party | identity-blank |
| the host signs 64 chosen bytes under an identity key | the group's key under a context that the asker picks and on an outside mu; refused under a fixed context of its own |  | identity_uses.rs |
| a restart on a flipped contribution, on a flipped reply, under another purpose | refused | nothing, a second kd, the key; the first gives the key once the test of stored bytes goes too | identity-restart-tests, identity-restart-and-byte-tests |
| the head of a replaced disk | the key, by the old hello or from recorded deals |  | identity_complaints.rs |
| Rime with hashed nonces, replays on one message | a forgery beside one corrupt signer, and by the coordinator alone; none beside a signer that draws anew |  | rime.rs |

## Layout of the code

| Part | File |
|-|-|
| from what shows to s1, and the judge of forgeries | src/algebra.rs, src/windows.rs, src/bits.rs |
| sessions of signing, and a corrupt evaluator | src/session.rs, src/cheater.rs, tests/signing, tests/pairs |
| parties and single requests in key generation | src/committee.rs, src/steps.rs, tests/identity_world |
| hosts, faults and requests that meet | src/hosts.rs, src/fault.rs, src/meanwhile.rs, variants/strike.rs |

## Verification

Lean checks none of this. The tests assert the outcomes as built, and the .out files log both outcomes of each variant.

## Limits

The failure of one attack shows that this particular attack fails, and proves nothing beyond that. The counts were obtained with fixed seeds, and they bound from above what an attack needs. Each variant chooses where its faults are injected. No attack measures timing or power. The crate does not implement resharing, the step that the points of R1 belong to, so that row runs on a model.
