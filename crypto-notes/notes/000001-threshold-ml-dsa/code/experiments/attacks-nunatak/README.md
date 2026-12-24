# attacks-nunatak

Attacks on [Nunatak](../../../specs/nunatak.md) and on [Nunatak on cores](../../../specs/nunatak-cores.md) make up this crate. They run against the crates that implement those specs, at ML-DSA-65 sizes. A play, as each attack is called, drops one or two protocol rules or adds events that the security model does not allow. Most plays have a control: the same move with all rules in place, or without the event. Rows marked *limit* hold with no rule dropped. In the tables, *key* means the adversary recovers s1 and signs with it a message that no one approved, and three unchanged verifiers accept the signature.

## Adversary model

One of the three parties is corrupt, except where a row states otherwise. The adversary controls the network and reads the messages and the state of the party it has corrupted. It also controls strangers and any second owner that an operator admits. Honest parties come from the crates, except in ideal batches, the refresh and the form with no oracle. No crate enforces the rules that fall to callers. Those rules are written in src/hosts.rs or in the test that drops them. A copy of a party is modelled by starting a new process on an old seed, an old clock and old messages.

## Running the attacks

Run the tests from the `code` directory:

    cargo test -p attacks-nunatak -- --nocapture                    # five minutes on 12 cores
    cargo test -p attacks-nunatak --features cores -- --nocapture   # nine minutes
    python3 tools/variants.py experiments/attacks-nunatak --only '^masks$'
    cargo test --release -p attacks-nunatak --test moved -- --ignored --nocapture

A play prints a line beginning with "play:", and its test asserts the outcome against the crate as built. A name in brackets refers to a file of variants, which [tools/variants.py](../../tools/variants.py) runs on a copy and compares with NAME.out. A variant file containing an edit runs the test as built and again with the edit. One without an edit runs it once.

The busy-nonce variant runs for about 20 core-minutes. By default three tests are ignored, each lasting up to ten minutes: one in moved, and the ones that cores-changed-stores and cores-repeats-in-signatures run.

## Nunatak

| Rule dropped, or event | Test | Control | Attack |
|-|-|-|-|
| *Signing* | | | |
| the mark spent, or its test, at either signer | spent (spent-\*) | one response on a nonce | key |
| E2 refuses a start on a busy nonce; 16 processes of E1, nobody corrupt | busy (busy-nonce) | the start is refused, and no nonce is opened twice | key from 383 differences for each piece, beside 439 signatures |
| new masks for each attempt | masks (masks) | no key | key from 5 or 6 nonces, with no release |
| a response tag | tags (tag-first, tag-second) | refused at the tag | 13 of 24 and 10 of 10 moved attempts sign on a nonce that FIPS 204 refuses |
| source and clock of a signer repeat | repeats | no key if only one of the two repeats | key from 5 or 6 pairs of messages 2, two messages 3 or two releases |
| the same at both signers, nobody corrupt | repeats | no key if one signer is hit | key to anyone from two signatures, in 15 of 16 pairs |
| a twin of E2 beside a good E1, on one consent | repeats | starts on another message are refused | two releases, and one signature |
| piece C moved at both signers in an import, under new digests | moved | no bound; refused if one copy moves or a digest stays | 21 true bounds on c s1 and c s2 in 62 releases |
| the same move in memory, on ideal batches | moved ([run](results/moved.txt)) | no bound | key from 38,165 releases of 1,024,000 attempts |
| the digest of a stored share, with no tag of the caller | moved (store-digest), stores (stores-digest) | the load is refused | a moved piece loads; pieces swapped without their pair keys give a corrupt dealer the key in one message 3 or one release |
| the digest on the bytes of an import; 4,096 zero bytes in the piece that the corrupt party lacks | stores (stores-handing) | the bytes are refused | key, although the import aborts |
| blind writes to a tagged store, by a writer who sees whether a load passes | stores | no key at a host that stops or encrypts | key after 405,263 loads on a piece, or 3,338 on its pair key |
| *limit*: the network, a corrupt dealer, a corrupt E2 | stalls | the same run, unchanged | lost nonces, a spent approval, aborts that name nobody |
| *limit*: values of z, on ideal batches | told | a stock signer: beyond 523,564 in 713 of 1,000 signatures | in 149 of 1,000 |
| *Batches* | | | |
| one exchange for each batch | second_run (one-exchange-\*) | the second run is refused | key from 80 or 90 releases, or from 80 messages 3 |
| the signers compare the dealer's digests and last points | false_dealing (chains, chains-and-last-points) | refused, also with the digests alone dropped | on a plan with an even count of blocks, a false dealing is kept after E2 answers 8,113 to 176,651 replays |
| all dealt bits go to E2 | false_dealing (dealt-to-first) | refused | a false dealing is kept: 119 to 135 bits for E1, flipped after the coins, make the proof pass |
| tags on hidden coins | coin_tags (coin-tags) | refused | one equation over GF(2^256) in the halves of E1, with no mask |
| the MAC on each body; pads that read the run | body_macs (body-\*) | each run stops at the changed message, also with the pads alone dropped | no MAC: the stop shows a hidden bit in 59 of 64 chosen batches; neither: a copy of E1 shows a bit at each of 1,280 coordinates |
| tags on coins, in [a dealer's proof with no oracle](../../../proofs/nunatak.md#26-the-check), formed from the crate's prover | asked_again (asked-again) | a dealer that takes the true coins alone | 88 requests show all factors of E1 |
| *limit*: replays, unused batches | batch_limits (batch-limits) | a stranger is refused | the dealer answers each replay; each batch adds 8,452 bytes at E2 until a discard |
| *Key generation* | | | |
| tags on messages | keygen_tags (keygen-tags\*) | refused | key: both signers keep s = 0; with no tag at all, also a key with a value out of range |
| a signature on all of round 1 | keygen_links | refused | key if it leaves out the head or the ciphertexts; if it covers them apart, after a leak and a repeat of seeds |
| a run digest of 64 bytes (here four) | keygen_links (short-run-digest) | refused | key after some 2^16 calls of the hash |
| two corrupt peers | keygen_peers | refused beside one | a share under a foreign public key |
| one holder of two numbers | keygen_peers | one identity key at two numbers is refused | key |
| *limit*: a process on a list of strangers is passed off | keygen_peers | refused with no signature of the corrupt party | an outsider holds a share |
| the list in the own seed, or one list for the seed and round 1 (by a hook); a twin on a list of strangers | keygen_peers (list-in-seed) | the twin stops | it keeps a share, and its approval signs under the true key |
| callers name no run, and two runs wait | keygen_peers | refused if the name is added to the keys | keys are filed under crossed names |
| the test of pk in an import | keygen_peers (import-test-of-pk) | all three refuse imports of two keys | one passes round 3, and two still refuse |
| an own seed leaks | keygen_seeds | nothing from another seed | the share; key in [the four cases of the specification](../../../specs/nunatak.md#limits-1), three of which also repeat a seed |
| the same in an import, and a seed repeats | keygen_seeds | nothing from another seed, or on a new one | a false piece hash is kept; key |
| a decapsulation key or a shared secret of ML-KEM leaks, and a seed repeats | keygen_seeds | for the first, no key on a new seed | key |
| a lasting secret in the seed | keygen_seeds (lasting-secret) | no key | key from a known source |
| *limit*, with no cap on stopped runs | keygen_ends | | 11 to 28 stops fix four bits of pk; one honest party keeps a share alone |
| *Callers, owners and refresh* | | | |
| one record for a key, and a consent names its share, beside a false share | consents | refused, also with one dropped | the consent signs under the true key; the same after a restart if names are not stored |
| one process for a share; the strike of a consent on disk, and before the release | consents | one signature | two; for a late strike after a power cut |
| *limit*: a false share is stored first | consents | the true share is kept | the true share is refused |
| an approval names its maker's pair keys, at a host that moves it from a false share | consents (approval-share) | refused | a signature under the true key |
| the bytes of an approval leak | approval_bytes | no key once it is dropped | key from one signature |
| a reader's test of list, sid, job or label in a report | reports | no key is taken | list: a consent for another list signs; job, or list and sid: the adversary's key is taken; sid or label: a key that cannot serve |
| a split under two numbers; a former holder and one later read | splits | no key after a new split, once the old share is erased | key |
| the key, or the list, in the seed of a split | splits (split-reads-\*) | no key | key from a known seed or a repeat on a known key; from a repeat on a list with other numbers |
| new pair keys, or keys of the run for the parts of its seed, in a refresh; one read before it and one after | pair_keys | no key | key from an old signature, a record of messages or one request to the dealer |
| an old share goes once both others have stored | pair_keys | the key is kept | the key is lost |

## Nunatak on cores

These plays require the feature `cores` and run on [nunatak-cores](../../nunatak-cores), with at most f holders corrupt. Most of them use the coarse form. Where both forms run, NAME.out records the form. A *good* holder is an honest one that has not been copied.

| Rule dropped, or event | Test | Control | Attack |
|-|-|-|-|
| the salt of key generation repeats at one holder, beside f cheaters in the panel that opens t, or on two stores under one name | cores_keys (cores-repeats-in-keys) | refused on a new salt; no key beside a good holder in the panel | key at 3 to 9 holders; at 5 and 9 |
| with the record of a run: f + 1 retired stores; f stores and the ML-KEM seeds of the maker of the missing seed and one more holder; the dealer of a set-up | cores_keys | no key from f stores | key |
| copies of all honest signers; a copy of the last signer beside f corrupt helpers | cores_copies (cores-repeats-in-batches) | no key beside a good signer; nothing passes with no copy | key; 1,536 false ties pass |
| a dealer is resumed among 2f + 2 holders, beside f cheaters | cores_notes (cores-repeats-at-a-dealer) | refused on a new salt | key after 313 resumptions and one opening |
| all salts repeat, nobody corrupt | cores_pairs (cores-repeats-in-signatures) | no pair on new salts | key to anyone from two signatures on one attempt; on new masks from 14, 24 or 26 pairs at T = 2, 3, 5 |
| one admission of keys, and the test of the holders' digest | cores_lists (cores-second-admission, cores-holders-digest), cores_tag_keys (cores-foreign-tag-keys) | refused, also with the test alone dropped | key once f + 1 holders approve a message on a set-up with strangers; K from 768 attempts and K' from 48 |
| on slots, the helpers and signer v are corrupt or resumed | cores_tag_keys (cores-tags-on-slots) | nothing if v is good | K' of v from one resumption; with all three a false top is released |
| profile, origins, or list and profile, in a report | cores_lists (cores-reports-and-impostor) | refused | the adversary holds the reported key |
| with no reports, digest or trial: the owner in the name of an import, or from the link | cores_strings (cores-owner-in-name, cores-false-string) | refused | key from 256 attempts |
| the same: owner and public key in the name, and the public key in the pair keys of signing | cores_strings (cores-key-in-name\*) | refused, also with the name alone dropped | an approval for a false record starts an honest signer |
| new masks of tags for each attempt | cores_tags (cores-tag-masks) | no key | with no release, key from 17 batches of 32 with nobody corrupt, or 4 beside a corrupt signer |
| sealed form, nobody corrupt: the count of salts, under a constant source; all signers restart on old bytes | cores_sealed (cores-count-of-salts, cores-sealed-restart) | refused; refused on new bytes at one signer | key |
| a string on a wrong link and a retry; swapped links with no reports, digest or trial | cores_links (cores-wrong-links), cores_swapped (cores-swapped-links) | no key after a new split, or from its own string | key; key from two releases with the string of number 2 |
| another rho, bound again by all hosts (exact form); blind writes, also under a tag | cores_stores (cores-changed-stores) | no key on the true rho, or at a host that stops | key after 2,500 releases; after 469,836 loads |

## Source layout

In src, the modules group and hosts implement the honest parties and their callers, and insider and turns implement a corrupt signer or dealer. The module frame reads and writes frames, dealing forms the values of a batch, and wire and runs do the same for a key generation. In the module ideal, a trusted party computes a batch, and a test compares it with the real one. The module cores supports the plays on cores. Arithmetic modulo q is in ring, linear and pair_keys; fit, slabs, bounds and tops fit a short polynomial; and judge is the forger.

## Verification

No part of this crate has a proof in Lean.

## Limitations

If a play fails, the only thing learned is that this play fails. The counts hold for the seeds that the tests use and for these solvers, some of which compute in floating point. A count from a search is one draw, and a better solver may get by with fewer samples. The refresh and the form with no oracle are modelled inside the plays, which form the second from the crate's prover and carry out steps 1 to 3 of [the refresh](../../../proofs/nunatak-refresh.md) on ideal shared secrets.
