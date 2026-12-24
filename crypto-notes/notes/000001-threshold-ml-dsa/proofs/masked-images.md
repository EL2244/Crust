# Masks on the commitments: rules and argument

[Masks on the commitments](../ideas/test-split/masked-images.md) add session rules to the all-live signer and to Rime on a ramp. We specify them here, with tables of inputs for keys, for a signer and for an honest coordinator. We then prove the facts on tags that the rules secure, sketch how the static, classical bounds of the two signers survive, and use a toy to show what goes wrong when a rule is dropped. [The adaptive proof for Rime on a ramp](rime-wider-adaptive.md#5-the-late-binding-form) builds on rules 1, 2 and 3 and on Tables B and C, read for a ramp, under keys reserved for it and with all of the reserve. Rule 4 and Table A play no part in it. The reserve is $`V_0 = 2 \cdot 1183^2`$ throughout, and $`h`$ denotes the number of signers certain to be honest, which comes to $`N - T + 1`$ if all are live and $`T - f`$ on a ramp.

## What changes in a session

Steps are as in the specifications of [the all-live signer](../specs/all-live.md#6-a-session) and [the ramp](../specs/rime-wider.md#7-a-session), the two *bases*. To mark this form, a row adds 64 to its first byte, wherever that byte stands. With that mark, the record and $`\mathsf{gid}`$ determine the form for the life of a key. A party or coordinator follows the steps below on such a key, and never runs the Commit of its base on it. When all are live, $`S`$ is the set of all $`N`$ parties, and messages do not name it.

1. *Offer,* one round ahead of Commit, which may ride on the last round of the session before, as a message of its own. Party $`i`$ sends the handle $`H(\text{handle}, \mathsf{gid}, i, 48\text{ fresh bytes})`$ of 64 bytes, and keeps it in memory. Rime has this step, where the next handle rides on the reply to Commit, and so have the ramp's bound sessions. The request of Commit carries one handle for each signer, and on a ramp $`S`$. In one act $`i`$ takes the handle that stands at its place, which serves once, and then refuses unless $`S`$ passes the test that Reveal makes on it. Put $`\mathsf{tag} = H(\text{image}, \mathsf{gid}, S, \text{handles})`$, 64 bytes, with $`S`$ in 8 bytes as on a ramp.
2. *Commit* rounds $`\mathbf{d}_k = \bar{\mathbf{A}}\bar{\mathbf{y}}_k + \sum_{j \gt i}\mathbf{M}_{ij} - \sum_{j \lt i}\mathbf{M}_{ij} \bmod q`$, with $`j`$ in $`S`$, in place of the image. $`\mathbf{M}_{ij} = H(\text{veil}, k_{ij}, \mathsf{tag}, k)`$ expands the pair's key under a label of its own, ten bytes for each of 1,536 values.
3. *Reveal* refuses any other $`S`$, and $`\mathsf{ssid}`$ hashes the tag too. Without it a coordinator could cross the states of two tags, and release sums whose images are not the fixed ones: in [a toy](../code/calc/variants/masked_images_inputs.py) states under two tags release a sum in 4 of 4 plays, and in none under the rule.
4. The test of a piece or rest takes $`\lceil V_0/h \rceil`$ for $`V_0`$. Each row takes $`\gamma = 1 - V_0/hV`$, a new $`B`$ and a table solved for them. Rows with Rime's own test are not covered. The all-live signer takes the ramp's pad of four draws, with its variance in step 3 of Accept, where both sides grow by 28 bits, since an accept bit now costs more for each error in the score. With its three draws Games 3, 6 and 9 of [the bound below](#what-the-rules-secure) would lose up to about 11 bits at 12 corrupt of 25 and 16 bits at 16, at the lemma's error $`2^{-44}`$ of the score (8 and 11 at the exact $`2^{-44.5}`$), against 1.0 and 1.1 with four draws, in sessions of the mean count of attempts.<sup>[computed](../code/calc/variants/masked_images_pad.py)</sup>

Each session grows by 64 bytes up, and by 64 bytes down for each signer, excluding heads, the Offer request if all are live, and $`S`$ on a ramp.

**Inputs.** Tables A to C conform to [the rule on tables of inputs](../specs/definitions.md#descriptions-inputs-and-parameter-sets). They list the new steps and the steps whose inputs change, and steps, inputs and duties not listed are read *as the base*. In a cell that holds two lists of checks, the first belongs to the all-live signer and the second to the ramp. No role acts as judge, the verifier is the stock one, and no mask is opened at any step. Offer answers each time it is asked, always on fresh bytes. A request that picks no handle or state has no effect, and a refusal at any later point consumes what the step took, as in the base.

**Table A.** Keys. Beside the premises of its base, a row of this form needs a table for its test that meets the premises of [Lemmas 3 and 4 on the summed image](local-cores.md#4-four-lemmas) for each count $`g`$ of honest signers from $`h`$ to $`\lvert S \rvert`$. It lists $`\Xi(g)`$ at its $`\gamma`$ and $`f'_F`$ for each such count, at values with which Game 9 loses no more than in the base. If all are live it also lists a digest of its table, and on a ramp the table is certified.

| | Role and step | What comes in | Read as | Source and test |
|-|-|-|-|-|
| A1 | dealer, party at key generation, coordinator | row | trusted and picked | from the caller, among the rows of this form in the build; its first byte is 65 or 66 if all are live, and on a ramp 65 with the last byte 1, so that group estimates, Rime's own test and bound sessions are refused; numbers and table come from the build; if all are live the table is tested against its listed digest, as [section 3 of the base](../specs/all-live.md#3-parameters) asks, and on a ramp the digest of the row in description and record must be the build's; $`h \ge 2`$ and $`\lceil V_0/h \rceil`$ are formed |
| A2 | dealer, Deal | keys, own bytes | as the base | the tests of the base; if all are live, Passes by rule 4 |
| A3 | party, key generation on a ramp | description, entries | as the base | (V1) to (V5); the description holds the row and its digest; (V7) by rule 4 |
| A4 | party at Load; coordinator | record; its row; parcel and seal | trusted; picked; as the base | the record comes, and its gid is compared, as the duties of the base say, and the row is that of A1. A party makes (V1), (V2) and (V8); on a ramp (V7), and for a dealt key first the tests of row, origin, digest, tag and seal in [section 6 of the base](../specs/rime-wider.md#6-key-generation). Passes and (V7) go by rule 4. Tag and seal tie the parcel to its record, so a record with another first byte loads no parcel, and a key never changes its form |
| A5 | outsider | key, holders, row | as the base | one authenticated string from the dealer, or CheckRecord on a description that it trusts |

**Table B.** A session at signer $`i`$.

| | Step | What comes in | Read as | Source and test |
|-|-|-|-|-|
| B1 | Offer | 32 bytes; on a ramp 16 bytes of gid, and nm | free; formed and free | exact length; gid as at the Commit of the base; 48 bytes from its own source, never from a request; it keeps the handle with gid, $`i`$, the link of this request and nm. A cap on handles holds for each link, and drops the oldest of this link. The head of the reply is the base's, at step 4 with gid as its name and on this request, or on a ramp at step 0 on nm |
| B2 | Commit | head | free; on a ramp formed | the form comes from the key's row, whose first byte names it: no Commit of the base on this key, and no Offer on a key of the base; 32 bytes; on a ramp step 1 on the nm of the handle |
| B3 | | $`S`$ | formed; on a ramp picked | all $`N`$; on a ramp $`T`$ parties among 1 to $`N`$, $`i`$ among them; places are ranks in $`S`$ |
| B4 | | the handle at the place of $`i`$ | picked | kept under B1 for this link and unspent, and spent in the same act. A repeat of the whole request gets the stored bytes or nothing, in place of the all-live signer's retry on new bytes |
| B5 | | the other handles | free | $`\lvert S \rvert - 1`$ strings of 64 bytes; a copy of the own handle among them is taken, in place of the rule that a picked item stands once in a message |
| B6 | | none | formed | 48 further fresh bytes for tk; the tag from its own gid, $`S`$ and the whole list; a mask for each other $`j`$ in $`S`$ and each $`k`$, added modulo $`q`$ before Cell; the state keeps $`S`$, the tag, the link and nm. If all are live, the head of the reply reads the whole request |
| B7 | Reveal | head, ctx and msg, own digest | as the base | (V3), (V4), (V9); (V8), (V9) |
| B8 | | $`S`$, on a ramp | formed | equal to the kept set, which serves all later steps |
| B9 | | the other digests, sum | free | exact lengths; ssid hashes the kept tag after the parts of the base |
| B10 | Flag | head, seeds | as the base | (V5), (V9); (V8), (V10); its own picks; in both forms draws $`4k`$ to $`4k + 3`$ for attempt $`k`$, at the variance $`2^{31} + 2^{59} + 2^{87} + 2^{115}`$ (rule 4); coin and table in the form of its base |
| B11 | Respond | head, attempts | as the base | (V6), (V7), (V9); (V8), (V11); masks over the kept $`S`$ |
| B12 | restart | key, count of sessions | as the base | the key loads again by A4, on a ramp for a dealt key only, since a generated key ends with its process; the count of sessions runs on over all restarts, as [section 7 of the all-live signer](../specs/all-live.md#7-what-the-caller-must-ensure) and [section 8 of the ramp](../specs/rime-wider.md#8-what-the-caller-must-ensure) ask; handles, states and stored replies lie in memory only, and end |

**Table C.** An honest coordinator. It holds no secret, and a refusal by a signer names nobody.

| | Step | What comes in | Read as | Source and test |
|-|-|-|-|-|
| C1 | Offer | none | formed | 32 bytes drawn afresh for each call, or on a ramp 16 bytes of gid and a name nm that no other session has; a retry repeats the request, and one reply counts for each place |
| C2 | | link and head of a reply | as the base | the link gives the place, and a reply under another head than that of B1 is silence |
| C3 | | handle | free | 64 bytes, and another length names the sender |
| C4 | Commit | none | formed | $`S`$ among the parties that replied to this request; a fresh head for each call, or on a ramp the nm of C1; each handle enters one list only; it forms tag and ssid as the signers do |
| C5 | later steps, restart | replies | as the base | after a lost reply to Commit with no stored copy it starts again at Offer, and the states on the old list are lost; at a restart it drops its handles and sessions |

Three duties come on top of those of the bases. First, the host never copies or restores a kept handle: handles, states and stored replies lie in memory only and end at a restart, and a party whose handle is copied or repeated counts as corrupt. Second, a party keeps images and masks secret permanently, and $`\mathbf{d}_k`$ until Reveal. Third, it forms masks in constant time.

## What the rules secure

*Facts on tags.* We disregard repeated fresh bytes and collisions of handles and tags. A tag records a fresh value of each honest party that commits under it, at the place of this party, which the set in the tag determines (B1, B3, B4, B12). This leaves a signer with at most one state under a tag, and a mask with one use at each end. In all of its steps, a state under a tag reads the set that the tag hashes (B3, B8), and $`h`$ or more honest signers belong to this set. If the masks are uniform and some honest signer never commits under a tag, the honest $`\mathbf{d}_k`$ under that tag are all uniform. If instead all honest signers commit under it, the honest $`\mathbf{d}_k`$ are uniform given their sum, which is the summed image $`\Omega`$ plus known masks. For a release, all honest signers must hold the same label, and with it the same ssid and the same tag (B9). In a session that runs to completion, each honest signer binds it with its one state under the tag, and Flag needs the seed of every signer, so no accept bit goes out before the last Reveal (B10).<sup>proof</sup> On the toy below, with a lying coordinator walking at random, these facts on states, sets and order fail in 0 of 8 walks in each form. Dropping any one of seven rules, and only that rule, makes some walk fail.<sup>[measured](../code/calc/variants/masked_images_inputs.py)</sup>

*Free fields.* The request of Offer and the head of B2 feed only into heads, and the other handles feed only into the tag and a head, which is why the facts hold for all of their values. The entry of a list of B9 at the place of an honest signer may be a string other than the digest of its state under the tag, say its digest under a second tag. If so, this signer never binds the session, and nothing is released. The bits that follow lie at admitted challenges that the view fixes, a case that Lemma 3 on the summed image accommodates. The sum is free to the same degree as in the bases. Refused tries touch only public values, save for failed draws, whose cost Game 6 bears, and $`Q_{\rm off}`$ below counts repeated offers.<sup>proof</sup>

*Bounds.* The setting is static corruption, classical queries and a row of Table A with $`h \le 27`$. We follow [Theorem 1 of the all-live proof](all-live.md#3-the-theorem) and, on a generated key, [Theorem 2 of the ramp's proof](rime-wider.md#5-unforgeability-on-a-ramp), whose games are numbered alike, with $`g`$ honest signers. Both bounds go through with the changes below.<sup>sketch</sup>

- *Game 1* adds aborts at repeated bytes of Offer and at collisions of handles and tags. The bound grows by $`Q_{\rm off}^22^{-385} + Q_h^22^{-513}`$ for $`Q_{\rm off}`$ offers under one key ($`2^{-201}`$ for the first term at $`2^{92}`$ offers). On a ramp the first term is multiplied by $`R`$. Offers count whether used or not, since it is the coordinator that picks which handle goes on.
- *Game 4* takes goodness at $`2^{-111}`$, [at the same cost](local-cores.md#4-four-lemmas).
- *Game 6* makes the masks $`\mathbf{M}_{ij}`$ uniform and so adds $`Q_ag(g-1)1536 \cdot 2^{-105.1}`$ to $`\Lambda_{\rm s}`$, an amount under $`2^{-12}`$ at the counts of attempts in the rows of the bases. If all are live, Lemma 2 there is applied with four draws, as in point 3 of [the ramp's Lemma 9](rime-wider.md#53-the-release), which changes 2819 and $`2^{-91}`$ in $`\Lambda_{\rm s}`$ to 2820 and $`2^{-118}`$.
- *Game 7* assigns each honest signer a nonce, used or not, at the first Reveal under a tag, and draws $`\Omega`$ at the first bit or the last Reveal. The facts above ensure that it reads $`\Omega`$ first, bits next and the release last.
- *Game 8* reads the masses of the last $`\mathbf{d}_k`$, which are those of $`\Omega`$.
- *Game 9* applies [Lemmas 2 to 4 on the summed image](local-cores.md#4-four-lemmas). Their statements cover shifts in the first part. When shifts lie in both parts, with the filter at 1,250 and $`\varpi^2 = V_0/hV`$, each covariance in their proofs is at least $`\varpi^2\Sigma`$, or half of this, and $`h\varpi^2\Sigma/2 = \Sigma_0`$. Together these let the same steps go through. The variances $`1183^2/h`$ are larger than the 50,000 that these steps demand. If all are live, $`f_F`$ in $`\Lambda`$ becomes $`f'_F`$. On a ramp Lemma 4 replaces Lemma 9 (d), at $`\mathbf{s}^{\ast\ast}`$ and $`\mathbf{o}_S`$, and $`\Lambda = 4Q_s\Xi^\ast + TQ_a(f'_F + \alpha(e_{\rm s} - 1))`$, where $`f'_F`$ is evaluated at $`g = T`$.
- *Game 10* draws the other $`\mathbf{d}_k`$ uniformly and solves for the last.

This sketch presupposes the table. The tables behind the figures of rule 4 are [judged](../code/calc/variants/local_cores_tables.py) in double precision and are not certified, and for that reason no row stands under it. The sketch says nothing about the quantum bounds of the bases or about a dealt key on a ramp.

## What dropped rules give away

The cases below each drop one rule, or a handful of rules together. They run at 3 of 4, where two parties are corrupt if all are live and one on the ramp, with the exception of the case on A1, which leaves one honest signer. Keys come from a dealer, in both forms one seal represents the tie of parcel and record, and the links are ideal tags. A [toy](../code/calc/variants/masked_images_inputs.py) sized like ML-DSA-65 runs each case twice, once with its rule and once without. With the full set of rules in place, all 42 of its attacks fail, and as soon as their rules are dropped they succeed, in each form to which they apply. In each form, honest runs sign 40 messages for a stock verifier. In the toy, Sample draws rounded normals, all of the share is taken as a rest, a session makes three attempts, and the all-live signer uses the bound and table of row 5 of 9. These choices leave the toy exercising the steps but not the attempts that masks save. Rules of Tables A, B and C that appear in no case were not tried. For each case, the table records what showed or passed once the rule was dropped, and rules joined by *with* are dropped together.<sup>[measured](../code/calc/variants/masked_images_inputs.py)</sup>

| Row | Rule dropped | What showed or passed |
|-|-|-|
| A1 | a row of the build, with $`h \ge 2`$ | one image and one response showed |
| A2 to A4 | the reserve at the dealer, with the reserve at Load; on a ramp, the reserve at Load | a piece beyond the bound loaded; a rest beyond the bound loaded |
| A2, A4 | the reserve at the dealer; the reserve of rule 4 at Load | an honest parcel never loaded; a sound key never loaded |
| A4 | the tie of parcel and record; the comparison of gid at the coordinator (each on a changed record, which the dealer's link also bars) | approvals for the row of the base signed under the key; no sum signed |
| B1, B4, B12 | own bytes at Offer; the handle at its place; one use; one act; the end of handles at a restart | each time a difference of two images showed |
| B1, B4 | the link of the offer; a cap for each link | another coordinator spent the handles; it pushed them out |
| B1 | the step in the head, on a ramp | an honest party was named |
| B2, B3 | the form from the row; all $`N`$ | the Commit of the base showed one image; so did a named set |
| B3, B6, B7, B11 | the size of $`S`$, at both steps; its range, at both steps, with the refusal, at Commit and at Respond, of a pair key that the signer lacks | one image and one response showed |
| B6 | the tag reads the handles; a mask reads the tag; it reads $`k`$ | a difference of two images showed |
| B6 | the tag reads $`S`$; it reads gid, beside two keys with equal pair keys | a signer had two states under one tag, and a sum of images off its tag showed; a sum across two keys showed |
| B6 | ten bytes for a value; masks before Cell; masks over $`S`$ | at two bytes one image showed within $`2^{18}`$; the sum of the cells of the single images, which the summed image does not fix, showed at all 1,536 places, against 931 under the rule; no honest run signed |
| B6, B7 to B12 | own bytes at Commit; the approval; one use of a state; the end of states at a restart | each time a forgery |
| B6, B12 | further bytes at Commit, with the end of handles at a restart | a forgery |
| B6, C4 | the whole request in a head, with the fresh head of Commit | late replies stalled each session |
| B8 | the kept set | a sum was released without a signer of its tag |
| B9 | ssid hashes the tag | a sum was released on nonces under two tags |
| B10 | the test of seeds against their digests; the variance of four draws | bits came before the last Reveal; accept bits followed the sign of the pad and were fair coins |
| C1, C2 | a fresh request; the head; the link | late offers stalled each session; the same; an honest party was named |
| C3, C4 | the length of a handle; one list | a false length went unnamed, so a cheater ended sessions with no name, as silence does under all rules; honest runs stalled |

The cases make no attempt to turn an image that shows, or a release off its tag, into the key; [the lemmas on the summed image](local-cores.md#4-four-lemmas) do not cover such a view. The [script](../code/calc/variants/masked_images_inputs.py) also tries 17 drops under which its moves still fail. Among them are the size of $`S`$ at one step only, any two of the three tests on its range, and further bytes at Commit only. All such a failure shows is that the move needs more.
