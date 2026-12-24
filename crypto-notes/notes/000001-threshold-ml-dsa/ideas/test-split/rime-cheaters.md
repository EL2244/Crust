# Identifiable abort for Rime

Because [Rime](rime.md) masks its partial responses, a failed session cannot be attributed to any signer. The two variants below have separately checkable responses. *Open Rime* drops the masks, hands each key piece to one signer without splitting it, and makes most of a signer's rejections provable. *Clear Rime* does not touch Rime's key pieces and masks only the fractional part of each nonce, which in every coefficient is a half or zero. Both support $`T`$ of $`N \le 5`$ at ML-DSA-65, and clear Rime does the same at ML-DSA-87. Each uses one round before the message, which already names the signers, and two rounds after it. In the random oracle model, open Rime is unforgeable against $`T-1`$ static corruptions under MLWE at the widths it uses and SelfTargetMSIS, with ML-DSA-87 for identity and session keys (with the forger choosing the signer's randomness), ML-KEM-1024 and a PRF. The result also holds at $`N = T`$, but there its lattice terms are divided by the rate at which keys pass the key check, and that rate has no proved lower bound.<sup>[Lean](../../lean/Rime/Statement/Further.lean#L180 "Rime.OpenFormForgery")</sup> We claim no bound for clear Rime, which is an idea toward the same goal. A [specification](../../specs/rime-variants.md#6-the-open-form), [a proof of unforgeability](../../proofs/rime-variants.md#6-the-open-form-unforgeability) and [a proof on names](../../proofs/rime-names.md) exist for open Rime, and [a specification](../../specs/rime-clear.md) for clear Rime. A [companion page](../across/cheaters.md) contrasts how other designs identify cheaters.

## Identification in masked Rime

In FROST a faulty partial signature fails a public check, and the coordinator excludes its sender. Naming the party that made a session fail is known as *identification*.

In Rime each signer runs the rejection test for itself and masks the response it sends. Pairs of signers derive the masks from keys they share, arranged to cancel in the sum, and that sum is all the coordinator sees. Under these masks a corrupt signer can make a session fail in two ways that cannot be attributed to it:

- It reports a rejection on attempts that the others accepted. Honest signers reject half of all attempts or so; frequent rejection is consistent with honest behaviour. At 3 of 5, two corrupt signers can share out the attempts and block them all, while each rejects at the honest rate. This requires rejection rates summing to at least 1 over the signers. With stock pieces and up to five parties, three or more signers satisfy it. It fails for two signers there, and for three at [some rows with Gaussian pieces](../../proofs/lower-bounds/reject.md). When it fails, signers can block every attempt only if one of them rejects above the honest rate, and [a count over many sessions](../../proofs/cheaters.md#1-refusals) shows that.
- It adds an error to its response. The error hides under a mask it shares with an honest partner, and the coordinator cannot tell the two apart. Any rule for assigning blame hits the honest partner as often as the corrupt signer.

After either deviation, all the coordinator can do is try other signer sets.

## Open Rime: whole pieces and checkable responses

Rime splits the key into short *pieces* that add up to it. Each piece is held by $`N-T+1`$ parties, which guarantees that any $`T`$ signers hold every piece between them. At 3 of 5 that makes ten pieces. A signer's response is its nonce plus a shift equal to the challenge $`c`$ times the signer's share of the key. Rejection sampling conceals the shift.

If a piece is split between two signers, a fraction of it enters each of their responses, and sending a response in the clear would reveal that fraction. Open Rime avoids this by assigning each piece undivided to one signer, an approach [Mithril](https://eprint.iacr.org/2026/013) also takes. Of a piece's holders who sign, the one with the lowest index receives it. At 3 of 5 this puts 6, 3 and 1 pieces in the three shares; Mithril's balanced partition gives each share at most 4.

The nonces track the shares. The widest nonce goes to the first signer and the narrowest to the last, with their sum within the verifier's single bound. The pieces are Gaussian at [rebalanced widths](rime-shorter.md#rebalanced-key), which keeps the shifts short. These widths are larger in $`\mathbf{s}_1`$ and smaller in $`\mathbf{s}_2`$ than those of a conventional key.

Undivided pieces make each response checkable. The public image $`\mathbf{t}^{(i)}`$ of signer $`i`$ is the sum of the images of its pieces. As in Rime, signers send their commitments under one-time pads and open the pads once the message is bound. Responses travel in the clear. With the pads open, the coordinator checks that $`\mathbf{z}^{(i)}`$ is short and that $`\mathbf{A}\mathbf{z}^{(i)} - c\mathbf{t}^{(i)}`$ is close to the signer's commitment. The check is taken from [del Pino, Espitau, Niot and Prest](https://eprint.iacr.org/2025/871), a preprint that [Hermine](https://eprint.iacr.org/2026/419) has since replaced. A response that passes the check is the correct one; a second short response to the same commitment would solve MSIS.

This check does not catch a piece that the parties generating it made too long at key generation; every response would still pass. A second check deals with this case. The coordinator multiplies each response by the conjugate $`c^\ast`$ of its challenge and adds the products up over the session. While the nonces average out, the terms $`cc^\ast\mathbf{s}^{(i)}`$ accumulate, and a sum that comes out too long convicts the signer.<sup>[measured](../../code/calc/security/attacks-rime-long-pieces-open.py), with the check and without it</sup>

## Proving rejections

On average, an attempt in Rime passes with probability $`1/M`$. The signer computes $`\alpha`$ as the ratio of the target density to the density of its response, divided by $`M`$. It accepts if a uniform coin comes out below $`\alpha`$. Opening the coin would prove a rejection. However, a coin that causes a rejection lies above $`\alpha`$. Opening it would publish an upper bound on $`\alpha`$, a quantity that depends on the share.<sup>[measured on a model](../../code/calc/security/attacks-rime-open-coin.py)</sup>

Open Rime instead works with a public *level*, placed somewhat below $`1/M`$, the mean of $`\alpha`$. An *excuse* proves only that a coin exceeded this level, a fact that says nothing about the share. An honest signer's $`\alpha`$ almost always lies above the level, leaving an excuse available for nearly every honest rejection. The practice of proving a rejection by opening randomness dates from [Rückert's blind signatures](https://eprint.iacr.org/2008/322). After an abort, [Gennaro and Goldfeder](https://eprint.iacr.org/2020/540) open safe coins.

Excusing involves two coins. The first is committed in advance and combined with a later hash of the session so that it cannot be steered. It is used for one thing only, comparison with the level. The second, a private coin, decides whether to respond. Conditioned on being opened, the first coin is uniform above the level. The signer's move depends on the committed coin:

- A committed coin above the level lets the signer either respond or *excuse* itself by opening that coin. Verification rejects a false excuse.
- A committed coin below the level leaves no excuse. The signer responds, or else it *abstains*, sending nothing and proving nothing.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/rime-excuse-dark.svg">
  <img src="../../figures/rime-excuse.svg" width="640" alt="The secret acceptance ratio of an attempt lies almost always above a public level. A committed coin says on which side of the level the attempt falls, and a private coin decides the move. Under the level the signer has no excuse: it responds, or rarely abstains. Above the level it responds or opens the committed coin as an excuse.">
</picture>

**Figure 1.** A signer has no excuse below the public level, where an honest one responds nearly always (first signer at 3 of 5).

The private coin is biased so that the overall probability of responding is unchanged at $`1/M`$. Abstaining is needed in the rare case where $`\alpha`$ itself lies below the level. Responding at every committed coin below the level would then make the signer accept too often. As described so far, the abstention rate would depend on the share. The signer avoids this by multiplying $`\alpha`$ by secret noise of mean 1. The noisy rate differs little from one share or challenge to another, and a simulator draws the three outcomes from fixed probabilities at a small Rényi cost. Abstentions by honest signers are rare, and the coordinator counts abstentions.

In a model with Gaussian keys where each attempt is decided separately, open Rime's rule comes close to a limit. In that model, at the same rates of response and abstention, no rule that hides the key and excuses by opening such a coin forces a response much more often than open Rime's rule does ([Theorem B2](../../proofs/rime-variants.md#92-what-an-excuse-in-the-clear-must-cost)). The rule lies within 6% of this bound.<sup>[computed](../../code/calc/rime/excuses.py)</sup>

### Audits

A corrupt signer may also use a nonce that was not derived from the seed it committed to, for example one in which a few coefficients lie close to the bound used when a response is tested. For this reason, every session of $`K`$ attempts is padded with four extra attempts. Once all commitments and the message are in, the coordinator selects four attempts to *audit*, and for these the signers open their seeds. An audited attempt is never answered, since its seed gives the nonce, and a response on that nonce would give the share. Spoiling a session requires a corrupt signer to spoil many attempts. If it spoils $`x`$ of the $`K+4`$ attempts, the probability that none of them is audited is $`\binom{K+4-x}{4} / \binom{K+4}{4}`$.

## Identification guarantees

Corrupt signers are assumed to be classical and statically chosen, the PRF is modelled as a random oracle, and the coordinator is taken to be honest, with authenticated channels and [frames](../../specs/rime-variants.md#6-the-open-form) that tie each reply to the key, the step and the request. A signer whose message fails a check is *convicted*. When a session fails without any conviction, the coordinator *suspects* the signers that went silent or, if none did, those that abstained most often.

Identification copes with as many as $`\min(N-T, T-1)`$ corrupt signers. If at most $`N-T`$ are corrupt, every piece keeps an honest holder. When $`N = T`$, the limit is zero. Let the coordinator keep one batch open at a time and discard none, and call a batch *fair* if every honest signer approves it, keeps its state and replies in time. Inside this limit, and over many batches of open Rime, the share that are fair and fail without naming any cheater is at most $`2^{-6.5}`$ to $`2^{-4.9}`$, depending on size, under MSIS and two measured rates of the key.<sup>[proof](../../proofs/rime-names.md#1-model-and-theorem)</sup> In open Rime an honest party can be convicted only through a hash collision, a repeated draw, or a PRF collision under a key that a corrupt party chose.<sup>[Lean](../../lean/Rime/Statement/Further.lean#L186 "Rime.NoFraming")</sup>

Yet a careful corrupt signer can at most be suspected, never convicted. Because honest signers also abstain and go silent from time to time, any rule that convicted on these grounds would convict honest parties. A rule based solely on [accept bits](../across/cheaters.md), each signer's announced accept or reject, has the same problem when $`f`$ corrupt signers get to see the honest bits first and some $`f+1`$ signers have rejection rates summing to at least 1. As a result, the coordinator learns enough to exclude a party from the next session, yet holds no proof it could present to others.

A second coordinator can take advantage of this. An approval names no requester, and a party may bound the open sessions that coordinators share. If an honest party also serves another coordinator, that coordinator can spend the approval or fill this bound first and thereby make the party a suspect. Such a session is not fair, so the rate above leaves it out. Doing this to more than $`N-T`$ parties can block the message without any corrupt party being identified. Open Rime further depends on a timeout to determine which signers went silent. [ROAST](https://eprint.iacr.org/2022/550), in comparison, is guaranteed to complete FROST in no more than $`N-T+1`$ sessions and requires no timeout (Theorem 4.3).

## Clear Rime: masking the fractional part

Clear Rime goes back to stock pieces and allows two holders to split a piece $`\mathbf{s}_U`$ into halves. The sole reason Open Rime requires whole pieces is that nonces are integers. A response that has passed rejection sampling is a centred Gaussian, and the grid it lies on is all it reveals about the share.

The shift includes $`c\mathbf{s}_U/2`$. Consequently, if the nonce is an integer, each coefficient of the response is an integer or a half-integer according to the parity of the corresponding coefficient of $`c\mathbf{s}_U`$. Because ML-DSA-65 challenges are invertible mod 2, a single response discloses the piece mod 2 to any party that holds the other pieces.

Clear Rime accordingly masks the fractional parts and nothing else. Each pair of signers has a common *pair key*, from which the pair derives fresh bits, a bit per coefficient per attempt, and interprets each bit as either a half or zero. Each signer shifts the grid of integers by the halves of every pair it belongs to, and samples its nonce from a centred Gaussian on the shifted grid. Every half appears in two nonces, which makes the $`T`$ fractional parts add up to an integer (Figure 2). Apart from their sum, the fractional parts revealed by the two holders of a piece are random, and that sum does not depend on the hidden piece.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/rime-halves-dark.svg">
  <img src="../../figures/rime-halves.svg" width="640" alt="Two signers each carry half of the hidden piece. With integer nonces, a response is a whole or a half number according to the parity of the challenge times the piece, so one response shows that parity. If both nonces carry the same random half from their pair key, each response shows a random pattern, and the two halves still add up to an integer.">
</picture>

**Figure 2.** Eight coefficients for each of two signers. Dots on ticks are whole numbers, and dots between ticks have fractional part one half.

A corrupt signer may nonetheless use a wrong half. Its response passes the check, and the two signers in the pair are indistinguishable. Rime's masks enter the response after the commitment, but a half is already fixed in the commitment, so audits cover it: auditing an attempt opens each signer's pair bits for that attempt. With those bits public, a response to that attempt would expose a piece mod 2, so no honest partner may answer it. Hence signers exchange MACs on the session under their pair keys and respond only if all of them saw the same audits.

### Disputes

When the two signers of a pair open bits that differ, a dispute follows that lasts at most two further rounds. During it, each signer signs a hash of its value under its ML-DSA-87 identity key. The dispute can end in the following ways:

- If a corrupt signer signs the true hash, the value it opened convicts it.
- If a corrupt signer signs a false hash, the honest signer can open the pair key, which convicts the corrupt one.
- A corrupt signer that stays silent is suspected.

These signatures keep a dishonest coordinator from causing two honest signers to open their pair key. In clear Rime, these fractional masks are paired with the excuses and audits of open Rime.

## Costs and assumptions

Open Rime drops Rime's [even split](rime-shorter.md), the property that keeps each signer's share short. Its core relies on MLWE at rebalanced widths and on SelfTargetMSIS, i.e. on lattice problems whose parameters differ from those of ML-DSA. Its identification relies on MSIS at the parameters of ML-DSA.

Because clear Rime retains the standard pieces, its core targets the lattice problems of ML-DSA-65 itself. Its identification would rest on MSIS with roughly double that norm, which is a lattice problem at different parameters. Halves also need fewer attempts per session than whole stock pieces. The saving is largest at 4 of 5 and nil at $`N = T`$.<sup>[computed](../../code/calc/rime/fractions_rows.py)</sup> There is, however, no check on long shares in clear Rime. The second check, which covers the sum over a session, is run by open Rime only.

At 2 of 3 and 3 of 5, either variant transmits more bytes than masked Rime on the same pieces. The notion open Rime achieves is weaker than Rime's [released unforgeability](rime.md#security), in that every attempt in a session counts as given once all honest signers have opened their pads. Clear Rime targets that same notion. ML-DSA-87 remains in use during signing in both variants: under a session key in open Rime, and in clear Rime under the identity key during disputes.

Clear Rime has a mode in which signers announce their outcomes before they respond. Its sessions are small, yet many of them fail without any signer being named.

## Identification with masked responses

Identification can also be achieved while keeping Rime's masks. Following a failure, every signer gives a zero-knowledge proof that its masked response and its rejections derive from keys committed at key generation. This requires the proof system to evaluate the PRF and the sampler, and unforgeability would additionally depend on the zero knowledge of this large proof system. The approach is not developed here.

A variant of [Flurry](../test-skipped/flurry.md), which skips the rejection test, proves masked responses more efficiently. Its masks are linear in committed seeds, and there is no rejection for it to prove.

Masked responses are also proved by [Glaze with proofs on demand](../test-hidden/glaze-named.md), in sketch form, under Glaze's joint test. [Forced draws](rime-forced.md) prove them with local tests instead. Forced draws, also a sketch, apply among any 17 of 25, with an honest coordinator and a public board read by every party. In that setting every failed session is meant to end by naming a signer or in bad luck at close to the honest rate. A refusal to join or approve, however, is not named.

Forced draws have as their target the verifier of ML-DSA-87 on [the narrower key](../test-hidden/glaze-narrower-key.md#hardness-of-the-narrower-key), which resembles category 5 and is estimated to be at the level of ML-DSA-65, under lattice problems at other parameters. In a model with static corruption, classical queries and exact draws, they keep the short life of earned responses, $`2^{44}`$ attempts by each party.

## Limits

- Through an audit, a single repeated draw becomes a leak. In the event that a signer's random source repeats once, or its state is copied, an audit can open the seed of a nonce that answered in another session, and with that the share is known to the coordinator.
- An open pair key cannot be closed again. In clear Rime a dispute can open a pair key even when the partner was merely faulty, after which the responses of that pair make a piece known mod 2. With $`T-1`$ corrupt parties beside it, this weakens the key, and the loss lasts until the key is replaced. If thirds were used beside halves, two open pair keys of one signer would pin down a piece mod 6. Each coefficient would then have at most two possible values at ML-DSA-65, and the key would fall to lattice reduction<sup>[estimated](../../proofs/rime.md#8-what-the-theorems-do-not-cover)</sup>. For that reason clear Rime splits into halves and nothing finer.
- Where only corrupt parties hold a piece, neither form bounds how often a session fails with no cheater named. A slightly [spoiled key](rime-keys.md#spoiled-keys), whose holders publish an image that the piece does not match, can make sessions fail and point at nobody.<sup>sketch</sup> In clear Rime, $`T-1`$ corrupt signers with long pieces cause many sessions to fail, and no signer is named.
- Identification is weak in key generation: a key check that has failed is indistinguishable from one falsely claimed to have failed.
