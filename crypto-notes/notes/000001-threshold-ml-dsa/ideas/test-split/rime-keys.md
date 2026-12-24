# Key generation, recovery and repair for Rime keys

A [Rime](rime.md) key can be generated with no trusted dealer and no zero-knowledge proofs. Here we give that protocol, show how a party recovers its share from one seed and how a lost share is repaired, and explain why shares are not refreshed.

A Rime key is a sum of short pieces, each with a public image $`\mathbf{t}_U = \mathbf{A}\mathbf{s}_{U,1} + \mathbf{s}_{U,2}`$. The security proof needs one piece to stay hidden, a requirement that makes dealerless key generation all but trivial. Pieces are short vectors expanded from seeds. Among the holders of a piece, the one with the lowest index is designated its *dealer*. It chooses the seed and passes it on to the other holders.

Shortness needs no proof from any party. If a piece has an honest holder, that holder checks it. A piece without an honest holder offers the adversary nothing new toward a forgery. The error part $`\mathbf{s}_{U,2}`$ is included in each image, because [a noiseless image would reveal the piece](../test-hidden/open-commitment.md). Care is needed on two other points: the matrix must be unbiased, and none of the images may depend on the hidden one.

## Key generation

An untrusted coordinator relays all messages, and the parties stay in agreement through a running *transcript hash*. The overall structure and the recovery from one seed come from [ChillDKG](https://github.com/BlockstreamResearch/bip-frost-dkg). The signed second round is taken from [threshold Raccoon](https://eprint.iacr.org/2024/184) (section 2.3). Each party holds one long-term seed, used for this group and no other, and its ML-DSA-87 identity key is derived from that seed. Over a channel they trust, the parties agree on the list of identity keys.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/rime-keygen-dark.svg">
  <img src="../../figures/rime-keygen.svg" width="640" alt="Key generation in four rounds and a certification. Parties commit to coins and piece seeds, open the coins under a signature, deal seeds under ML-KEM while the images travel under a pad, open the images last, check their shares and sign the recovery data.">
</picture>

Figure 1: pieces are drawn only after the matrix is fixed, and images are opened only after all of them are fixed.

The protocol runs in four rounds and ends with a certification step.

1. Commitment. Each party sends a digest of a coin and digests of the seeds it is going to deal.
2. Opening of the coins. Each party sends its coin and a fresh ML-KEM-1024 key, and signs the two together with the transcript hash. The coins fix the seed of $`\mathbf{A}`$ and an identifier. Each piece is then expanded from its seed under that identifier, so no piece exists before the matrix.
3. Dealing. Each party sends an ML-KEM ciphertext to every party with a higher index. The ciphertext sets up a pair key between the two and transports the piece seeds that the sender deals. Dealers also send the images of their pieces, encrypted under a pad, with a digest of the pad's seed to bind them.
4. Opening of the images. Each dealer sends its pad's seed. As every image is already fixed by this point, none can depend on the hidden one.
5. Certification. Each party checks its pieces against their images and runs the [key check](rime.md#error-of-the-rejection-test) on its share for every signer set. It then encrypts its secrets under its long-term seed and signs the result.

In one more round each party acknowledges the key by a signature, after it has stored the recovery data and recovered from them. A group publishes and uses a key only when all $`N`$ acknowledgements exist. The key check can also make a run fail by chance.

## Attacks by corrupt parties on key generation

Corrupt parties can force restarts. If $`N \le 2T-2`$, they can also spoil a key during its generation and, given the means to clone a running process, plant a key of their choosing.

### Forced restarts

The signatures of round 2 put all honest parties on the same transcript before any secret is used, which limits the adversary to one key in any run. Still, any party can abort, and $`Q_g`$ runs give the adversary a choice among $`Q_g`$ keys. This multiplies Rime's forgery bound by $`Q_g`$, a factor that corresponds to the number of users in multi-user security.

For Schnorr signatures the factor disappears, owing to the random self-reducibility of discrete logarithms ([Kiltz, Masny and Pan, 2016](https://eprint.iacr.org/2016/191), Theorem 1.2), and the same step should go through for FROST. MLWE with short secrets is not random self-reducible, which explains why [Moulin, too, is charged for forced restarts](../test-hidden/moulin-keys.md). With [a matrix common to all runs](../across/keys.md), a reduction should be able to tie all the keys to one shared target through [the planting step for many keys](../../proofs/many-keys.md). The SelfTargetMSIS term would lose the factor, but not the MLWE term. [The share-estimate form](rime-shorter.md), a variant where a signer tests the difference between its share and a noisy estimate of that share, is a good match for the idea. The form needs MLWE to hold under another secret distribution, which is a lattice problem from ML-DSA's proof, taken at other parameters. The shared matrix brings in one more MLWE instance and raises the SelfTargetMSIS bound to slightly above that of the standard. The rate of failed key checks also becomes a premise.

### Spoiled keys

The adversary can mount this attack at no expense. If $`N \le 2T-2`$, the $`N-T+1`$ holders of a piece can all be corrupt and still be fewer than $`T`$, for instance at 3 of 4 or at $`N = T`$. They publish an image that the piece fails to match. The outcome is a *spoiled key*, which signs seldom, never, or only if one of those holders corrects its response. With fewer than $`T`$ honest parties left, such a coalition could block signing in any threshold scheme. What sets this apart is that the damage is locked into the key, names no cheater, and need not make a trial signature fail, since the cheater can correct its response ([runs](../../proofs/rime.md#8-what-the-theorems-do-not-cover)). Unforgeability is left intact.

An idea from [forced draws](rime-forced.md), for keys of small groups under ML-DSA-87's verifier, would close this gap under static corruption when no process is cloned: each party commits to its shares and proves statements about them, so that a certified record binds all shares to one short key in the presence of any $`T-1`$ cheaters.

### Planted keys

If running processes can be cloned, the same coalition can go further. A clone of a dealer is run forward on a side branch, where it opens its images prematurely. Back on the main branch, the $`N-T+1`$ corrupt holders choose the image they publish to suit those images, and so plant a key.

At 3 of 4, let parties 3 and 4 be corrupt. These two are the sole holders of one piece, and the one piece they do not have is the piece dealt by party 1 to party 2, so a clone of party 1 is all they need. In the general case, the pieces the coalition does not hold come from $`2T-N-1`$ dealers, and a clone of each is required, which brings the total to $`T`$ parties. Fewer clones let it cancel some of the images but not all. Assume that one of these dealers has a run drawing fresh bytes that never repeat, that this run is never cloned, and that no additional party is corrupted: in that case the cheaters can spoil the key but cannot forge. For $`N \ge 2T-1`$, the key is protected by one such run at any party that is never corrupted ([proof](../../proofs/resets-rime.md#4-cloned-runs-with-no-locks)).

The [bound sessions](rime.md#limitations) option excludes the attack whenever some party is *sound*. A sound party is never corrupted, at the time or afterwards. Its run, the one that certifies the key, draws fresh bytes that never repeat and is never cloned. If hosts keep [a count that holds under copies](../../proofs/rime.md#the-count-of-runs), the forgery bound carries at most $`(N - f)Q_g`$ on the lattice terms in place of $`Q_g`$. The terms for ML-KEM, for the PRF and for seed guesses carry the number of all honest runs, their copies included, and hosts have no way to count these ([Theorems 5 and 5′](../../proofs/rime.md#4-the-theorems)). When the option is on, each dealer encrypts its opening under pads computed from its pair keys and the transcript hash. In round 4 the parties indexed above the dealer send these pads. An opening becomes readable only when the honest parties indexed above its dealer all hold its transcript. The sound party holds a piece that no corrupt party has, which leaves two cases: it deals that piece, or it is indexed above the dealer of that piece. With the sound party answering on one transcript only, the image of this piece is never opened on a side branch. The attack can proceed only by cloning each party that stays honest.

When $`N = T`$, each party deals its own piece, so the attack needs those clones in any case and the option is of no help: given $`T-1`$ cheaters, one clone is enough to plant a key.

## Recovery from one seed

Apart from its long-term seed, a party stores no secret. The description of the group, the last transcript hash, the images and the $`N`$ signed ciphertexts make up the public *recovery data*. Together, seed and recovery data restore the share. The group must publish which key it uses, as several runs can produce several valid keys.

The signing steps neither write nor count anything. The host, the machine or program, with its store and all processes on that store, that runs a party, counts runs and sessions and records used approvals on disk. It keeps counts and records for all processes of a party together, in a store that must never roll back. A PRF derives the nonces from labels that hash the signer's fresh bytes. Memory holds each nonce for one session, and each step uses up the state of its predecessor. The upshot is that any number of processes may act for one party, and no nonce is ever used with two challenges, so long as no running process is [cloned](../across/state.md) and no random source repeats.

## Share repair

Shares are derived from sets of piece seeds. For $`N \gt T`$, each seed also has other holders, who can resend it. The catch is that in Rime as specified a party also holds pair keys from ML-KEM, which no helper has. Variants answer this by deriving all of a party's PRF keys from its piece seeds. A pair key is a hash over all seeds common to both parties, and when both parties are honest, one of those seeds is unknown to the corrupt parties. Our specification of the variants targets the form that [sends accept bits first](rime-shorter.md). A sound run of key generation protects the key as above, assuming [the repair duties](../../specs/rime-variants.md#4-keys-from-seeds-and-repair) are kept for all keys of the group, retired and unpublished ones included: a helper helps only under the published key, and a machine that has shown its ML-KEM key under any of them is protected like a share of the key in use, or destroyed ([proof](../../proofs/resets-rime.md#5-keys-from-seeds)). A run that repeats its bytes re-deals the same seeds, and so one false request, or one stray machine holding a retired key, can reveal the key in use on top of $`T-1`$ cheaters ([measured](../../code/calc/security/resets-rime-runs.py)).

In these variants, any $`T`$ helpers collectively hold everything that a lost party held. A helper encrypts the seeds it shares with that party to the new machine's ML-KEM key. The new machine can reject false seeds by means of public identifiers that key generation fixes for the seeds. *Share repair* completes in one round and alters neither the key nor the recovery data. The party's ciphertext in the recovery data can be opened only with its old long-term seed. To make up for this, a repaired party stores an encrypted copy of its share next to its new seed.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/rime-repair-dark.svg">
  <img src="../../figures/rime-repair.svg" width="640" alt="Repair at 3 of 5. Party 5 held six pieces. Each of them is also held by at least one of the helpers 1, 2 and 3, who send the seeds to the new machine under ML-KEM. The old machine keeps its pieces.">
</picture>

Figure 2: at 3 of 5, the six pieces of a lost party are all in the hands of three helpers. Each helper sends the three seeds it has in common with that party. The figure shows each seed once.

The danger is a false request. Each helper is obliged to confirm, outside the protocol, that the new machine belongs to the lost party. On a machine in several groups the confirmation also names the group's description, since another group can publish the same name.<sup>[measured](../../code/calc/security/second-committees-rime-repair.py)</sup> Where $`T-1`$ parties are corrupt, one helper that answers the adversary's machine reveals the hidden piece, and with it the key. A fault at a helper can do the same, with no false request involved. A helper checks its seeds and computes its message twice. This guards against a wiped seed but not against all faults. Every repair in which any $`T`$ helpers rebuild a share faces the first danger. The repair of Shamir shares by [Laing and Stinson, 2017](https://eprint.iacr.org/2017/1155) assumes secure channels to the true owner (section 4.1), so its model does not cover a false request.

With fewer corrupt parties, a Rime key can fall to fewer wrong answers than a key on Shamir shares, as each answer reveals whole seeds. Helper $`i`$'s answer for party $`p`$ reveals each piece that both of them hold, in other words each piece whose set $`U`$ contains neither of them. At 3 of 5 the sets $`U`$ have two parties each. Imagine wrong answers for the pairs $`\lbrace 1,2 \rbrace`$, $`\lbrace 1,3 \rbrace`$, $`\lbrace 2,3 \rbrace`$ and $`\lbrace 4,5 \rbrace`$. For any set of two parties, one of these pairs is disjoint from it, so all pieces are revealed, and the key is lost to four wrong answers without any party being corrupt.

Any machine that has ever received a share, or been approved to receive one, counts toward the bound of $`T-1`$. To move shares to new operators, the helpers need a common record of every machine that ever held a share or was approved for one, and a rollback of this record is never acceptable. It is shared state in the same way as [a count of signatures](../walls/leaks-and-counts.md), even though signers and verifiers never read it.

## Refresh

Repair does not revoke anything. The share left on the old machine is still valid, and $`T`$ shares leaked over any span of time reconstruct the key. A sharing of zero, added to Shamir shares, refreshes them. Short pieces admit the same refresh, but each epoch brings one more noisy observation of the key to a mobile adversary that corrupts different parties from epoch to epoch. Inverse variances add: after $`J`$ observations through noise of width $`\sigma`$ the width left is $`\sigma/\sqrt{J}`$. If the hidden width is to hold over $`J`$ epochs, pieces need to be at least about $`\sqrt{J}`$ times wider, and [short shares leak under any refresh](../across/old-shares.md).

[No refresh](../test-hidden/glaze-renewal.md#a-lower-bound-for-refreshing-short-secrets), be it run by a dealer or by MPC, escapes this growth. The setting is a passive adversary that reads a new random set of parties in each epoch and, on top of that, sees exactly the key minus the tested shares of each signer set, while all sets of $`T`$ parties sign without limit on the number of signatures. The hidden width is then preserved only if the mean variance of the shares that signers test grows at least linearly in $`J`$. The bound concerns vectors and linear estimates, and hardness is argued heuristically.

Key generation can secure a few epochs ([proof](../../proofs/rime-variants.md#10-renewal-for-fixed-committees)). In the variant with *committees fixed at key generation*, the number $`J`$ of committees is fixed, Gaussian pieces are drawn wide enough for $`J`$ observations, and each committee's seeds are derived from those of its predecessor. A published vector closes the gap between $`\mathbf{s}_1`$ and the sum of the first parts of the new pieces, and each committee counts as one observation. A repeated run of a resharing reproduces the earlier values and adds no information. The variant starts from [the form with share estimates](rime-shorter.md#share-estimates) and inherits its assumption. That assumption, MLWE on a grid, is a lattice problem of ML-DSA's proof at other parameters, with the secret Gaussian around known fractional centres. The more committees there are, the more signing costs. Its main limitations follow.

- The condition $`N \ge 2T-1`$ must hold, $`T`$ and $`N`$ stay fixed, and all new parties need to be online.
- Nothing stops old committees from signing, so the variant helps only where old seeds are destroyed.
- A key check that fails by chance breaks the chain.
- If corruption is adaptive, the proof loses, at every committee, a factor for guessing the corrupt set ([proof](../../proofs/adaptive-rime.md#5-committees-fixed-at-key-generation)).

[A renewal of Glaze's key on small groups](../test-hidden/glaze-renewal.md) draws fresh seeds for each committee, supports 17 of 25 with ML-DSA-87's verifier and can move $`T`$ and $`N`$ within the listed sizes. It also has limits: only a few committees are tolerated, with wider copies, and a dealerless key can be moved only in its tied form. Its [proof](../../proofs/glaze-renewal.md) is in the setting of static corruption and classical queries, and posits a budget of exposed parties that no step tests. A Rime key can instead [certify short-lived keys](../test-skipped/nilas-root.md) and sign little directly.

## Files

The repository holds the [specification](../../specs/rime.md), [variants](../../specs/rime-variants.md), [proof](../../proofs/rime.md) and [code](../../code/rime/), while [keys across designs](../across/keys.md) compares how the other designs handle keys.
