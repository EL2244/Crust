# attacks-moulin-helped

## Scope

This crate holds attacks on [packed Moulin](../../../specs/moulin-packed.md) and [helped Moulin](../../../specs/moulin-helped.md), which it runs at real parameters against the crates in [moulin](../../moulin). An attack either removes a single protocol rule, through a change that a file in variants names, or exercises an event that the specification excludes or lists as a limitation. Each attack comes with a control run. All forgeries are checked by verifiers that have not been modified.

The tests in tests/builds rely on build.rs, which copies two files of the helped crate with hooks inserted so that one party is able to run a different build.

## Running the attacks

    cargo test -p attacks-moulin-helped
    cargo test -p attacks-moulin-helped -- --include-ignored --nocapture
    python3 tools/variants.py experiments/attacks-moulin-helped    # about 25 minutes on twelve cores

## Removed rules

**Table 1.** Attacks with one rule removed. Against the crates as built, each attack fails. The files NAME.out hold both runs.

| Rule | With the rule dropped | variants/ |
|-|-|-|
| Packed: values have degree f + k - 1 | all signs and nonces; a forgery after 1,408 opened values | signs-degree, signs-degree-key |
| Packed: squares leave under a mask | all signs and nonces | signs-bare-squares |
| Packed: masks have degree m - 1 | 3,943 of 3,943 shares read from the miss, in a batch that then fails | signs-narrow-mask |
| Packed: the two relations on roots | the nonce shrinks to a fifth of its width, and the batch passes | signs-root, signs-inverse-root |
| Packed: a coin weighs the slots | rejected attempts sign | signs-slot-coin |
| Packed: tags of helpers at the commit point | with the sealed layer off, a forgery from one batch beside 2 corrupt signers at 17 of 25 | disclosure-helpers-count |
| Packed: a helper finds its own nonce in the list | with the layer off, a forgery from one signature with nobody corrupt | disclosure-own-nonce |
| Packed: a complaint may name a party that has left | one helper has honest signers named | blame-complaint |
| Packed: a shut last message is judged on hashes of tags | honest helpers count as silent | blame-last-message |
| Helped: contexts hash the public values | beside one other build, rejected responses or responses on a false commitment | builds-no-contexts, builds-online-contexts |
| Helped: six rounds need 2f + 1 holders | one lie releases all rejected responses | hosts-two |
| Helped: a party takes its role from its batch | signatures on an unapproved message | hosts-role |
| Helped: a key file on a batch of its sharing | the honest holders erase | hosts-file |
| Helped: the blind lies in the extension field | 15 equations a spoiled resharing, a forgery after 174 | tags-blind |
| Helped: equal weights and one order of masks | 16 equations a run, a forgery after 81, or the MAC key | tags-weights, tags-weights-on-tags, tags-order-of-masks |
| Helped: old parties tag through round 6 | copies of the new parties show the MAC key | tags-old-parties-leave |
| Helped: a resharing tests the echo and pads the term of an old party | with the layer off and both dropped, the shares of two holders and a forgery; either rule alone stops the move | gate-echo-and-pad, gate-echo, gate-pad |

## Events and limitations

**Table 2.** Events outside the specification and listed limitations, against the crates as built. The variants rounding, stalls, hosts and tags contain no change and store the outcomes of these tests.

| Event | What follows | tests/ |
|-|-|-|
| Packed: a repeat or a replay at a helper or a signer, layer off | run keys, shares and the key; nothing with the layer on beside one good signer | disclosure |
| Packed: a false rounding | it passes unless it is large and audited, 3.9 times for each catch | rounding.rs |
| Helped: a repeat or a copy at the honest signer | a forgery, with the layer on too | hosts/copies.rs |
| Helped: a read of memory or of a disk | a share of the key, or the values under recorded pads | hosts/kept.rs |
| Helped: misled approvals, old shares, a planted share | a forgery, or a false key that signs nothing | hosts/moves.rs |
| Helped: keys of a failed committee, a known MAC key | the MAC key or a forgery; then rejected attempts sign | tags/keys.rs, tags/shift.rs |
| Helped: a slip or another constant that no context holds | rejected responses, or a forgery | builds |
| Helped: lies, silence and helpers that leave | no batch, signature, key or key file, and nobody named; under a firm limit the plays with a helper that leaves sign, given spare parties | stalls.rs |
