# Arguments behind cheaper lists

This file proves three results about Simplex certificates that take the form of lists of ML-DSA-65 votes. [Announced lists](../ideas/chain/announced-lists.md) respond to the attack in the first and contrast their rules with the relay sets of the third. The page on [obstacles on a chain](../ideas/chain/obstacles.md) uses all three, for [withheld votes](../ideas/chain/obstacles.md#a-lower-bound-from-withheld-votes) and for [list traffic](../ideas/chain/obstacles.md#reducing-list-traffic). Theorem 1 puts a lower bound on the lag of any design whose validators compute a stock signature for every signer that a certificate counts. According to Proposition 2, passive wrappers around the consensus engine preserve safety. Lemma 3 caps how much fixed relay sets overlap, and a sketch works out how long they take to deliver a withheld vote.

[One script](../code/calc/obstacles/list-votes.py) computes the numbers of section 1, unless their mark names another. Each name in `code` names one of its rows.

The setting throughout is $`N = 3f+1`$ validators running Simplex with quorum $`T = 2f+1`$. In each view, an honest validator obeys three rules:

- (a) it notarizes at most one proposal;
- (b) it never casts both finalize and nullify;
- (c) it does not finalize a proposal until it has accepted a notarization of that proposal.

Certificates play one role in Simplex's safety: each accepted certificate on a subject counts $`T`$ validators, every one of whom cast it or is corrupt. The name for this property is *cover*, and [lists of votes](../ideas/chain/vote-lists.md#security) works out the step from cover to one chain. The rule on parents enters that step as well: a validator notarizes a proposal only if its parent is the epoch's origin or was notarized or finalized in an earlier view, and the views between the two are all nullified. Here, unlike on other pages, $`d`$ and $`\tau`$ are times and $`r`$ is a rate.

## 1. Withheld votes

**Model.** Links are point to point, and each carries one stream of bytes, whose timing holds no information. A byte between near validators takes $`d = 50`$ ms, and a validator uploads at most $`r = 125{,}000`$ bytes a millisecond over all its links. Of the honest validators, $`f`$ are far: nothing that they send from the proposal on arrives during the two phases. The other $`f+1`$ are near. One of them is the *holder*, and $`f`$ are *starved*. The leader is near and honest.

**The attack.** In each phase the $`f`$ corrupt validators send their votes to the holder, and they send nothing else. The votes arrive $`d`$ after the last near honest validator has cast its vote of that phase. Time 0 is their arrival in the notarize phase. Under the same schedule BLS gives every near validator the notarization by $`d`$ and the finalization by $`3d`$, up to the time to send 48 bytes to each. The *lag* of a design is the time of the last acceptance among near honest validators, less these figures.

**The class.** A design is in the class if, in each phase, a validator accepts a certificate only after it has computed, for each signer that the certificate counts, a signature that the stock verifier accepts on that phase's message, and if it accepts every such signature. Any coding, splitting, relaying and interaction is allowed. An honest validator holds its key alone and uses it only to sign. Nobody signs a phase's message before the proposal, and a corrupt validator need not sign it before it casts the vote.

**The cheater's signer.** It holds an honestly made key, draws $`\mathbf{y}`$ uniformly from the standard's box of $`(2\gamma_1)^{256\ell} = 2^{25600}`$ points with fresh coins, and repeats until the standard's tests pass. This is the signer that the scheme's proof analyses once ExpandMask is a random oracle. We assume that a share of at least $`p \ge 2^{-8}`$ of the box passes, for each cheater's key and both messages (the estimate is 0.195, from the 5.14 expected attempts of [Kwiatkowski, 2026](https://eprint.iacr.org/2026/2456); `pass-rate`). Let $`\varepsilon`$ bound the advantage of a forger that runs the design's programs, against strong unforgeability with this signer and against unforgeability with the signer of honest validators.

**Lemma 1.** Given the key pair, the hash function and all earlier messages, each value of $`\mathbf{z}`$ has chance at most $`2^{-h}`$, with $`h = 25{,}600 - 384 - \log_2(1/p) \ge 8L`$ and $`L = 3{,}151`$.

*Proof.* The accepted $`\mathbf{y}`$ is uniform on a set of at least $`p \cdot 2^{25600}`$ points. For each of the $`2^{384}`$ values of $`\tilde{c}`$, one $`\mathbf{y} = \mathbf{z} - c\mathbf{s}_1`$ gives a fixed $`\mathbf{z}`$. So at most $`2^{384}`$ points map to it. At $`p = 2^{-8}`$, $`h = 25{,}208 = 8L`$. $`\square`$

**Theorem 1.** Let $`f^2L/r \le d`$. For every design in the class, the notarize lag is at least $`f^2L/r`$ and the finality lag at least $`2f^2L/r`$, except with chance at most $`2f\left(\varepsilon + 2^{1 - f(h - 8L)}\right)`$. At $`N = 100`$ these are 27.45 and 54.9 ms (`bound-view-100`, `bound-final-100`). The term $`2^{1 - f(h - 8L)}`$ is about $`2^{-185}`$ at $`p = 0.195`$ (`slack-bits-100`) and $`2^{-131}`$ at $`p = 1/16`$. At $`p = 2^{-8}`$ it is 2. The whole signature closes this gap. Step 2 gives $`j`$ each signature in full, and the pair $`(\tilde{c}, \mathbf{z})`$ fixes $`\mathbf{y}`$, so step 4 also holds with $`h' = 25{,}600 - \log_2(1/p)`$ in place of $`h`$. The term is then at most $`2^{1 - 384f}`$ for each $`p \ge 2^{-8}`$. With $`h'`$ the theorem also holds at $`L = 3{,}198`$, with the term at most $`2^{1 - 8f}`$ and lags of 27.86 and 55.7 ms at $`N = 100`$.<sup>[computed](../code/calc/terms/lists_coins_cores.py)</sup>

*Proof.* Take one phase, and let $`\tau_0`$ be the moment at which the corrupt votes reach the holder.

1. A certificate that counts a far validator gives a forgery under its key. The forger runs the near programs and leaves the far ones out from the proposal on, so it never asks for that signature. Outside this event only $`f+1`$ honest validators are counted, and $`T = (f+1) + f`$, so each certificate counts all $`f`$ corrupt validators.
2. A starved validator $`j`$ that accepts has computed a valid signature for each of them. A cheater signs the phase's message once. If the signature of $`j`$ differs from it, then the honest programs, run with that cheater's key as the challenge, give a strong forgery. Otherwise $`j`$ has computed all $`f`$ responses.
3. Corrupt validators send $`j`$ nothing, and what far ones send from the proposal on does not arrive. Before $`\tau_0 + 2d`$, whatever reaches $`j`$ from other starved validators was sent before $`\tau_0 + d`$, when they had received nothing that the holder sent from $`\tau_0`$ on. So until then the view of $`j`$ depends on the responses only through the string that the holder sends to $`j`$ from $`\tau_0`$ on.
4. The $`f`$ responses are independent, so their tuple takes each value with chance at most $`2^{-fh}`$, given all else. Fix all other coins. There are fewer than $`2^{k+1}`$ strings of at most $`k`$ bits, and each fixes the output of $`j`$. So $`j`$ is right on such a string with chance at most $`2^{k+1-fh}`$. Put $`k = 8fL`$, and sum over the $`f`$ starved validators.
5. Outside these events, each starved validator that accepts before $`\tau_0 + 2d`$ has received more than $`fL`$ bytes that the holder sent from $`\tau_0`$ on. If all accept before then, the holder has uploaded more than $`f^2L`$ bytes, and the last of them arrive after $`\tau_0 + f^2L/r + d`$. If one accepts later, it does so after $`\tau_0 + 2d \ge \tau_0 + f^2L/r + d`$.

For notarize $`\tau_0 = 0`$, which gives the first bound. By rule (c) the last starved validator casts finalize after $`f^2L/r + d`$, so $`\tau_0`$ of the second phase lies after $`f^2L/r + 2d`$. Step 5 puts the last acceptance after $`2f^2L/r + 3d`$. One forger for step 1 and one for step 2 serve both phases, and each guesses one of $`f`$ keys, which costs $`2f\varepsilon`$. Step 4 costs $`f \cdot 2^{1 - f(h - 8L)}`$ in each phase. $`\square`$

The premise $`f^2L/r \le d`$ holds at these rates up to $`f = 44`$. For larger $`f`$ the proof reaches only $`d`$ per phase, since starved validators can exchange slices over one more hop. The lags of the two phases accumulate only because the corrupt validators cast their votes last in both.

The class excludes designs of three kinds:

- it refuses some valid signatures (a cap on length);
- a phase reuses a signature that peers already hold;
- a succinct proof takes the place of the list, since its verifier computes no signature.

In the model the only cost is bytes. A proof shorter than $`fL`$, 104 kB when $`N = 100`$, accordingly makes for a smaller lag, and nothing is charged for the time needed to produce it (`proof-room-100`). The condition that every valid signature is accepted plays no part in the proof of Theorem 1. Its purpose is a fair comparison with BLS: a refused vote is an abstention, and BLS also stalls on abstentions.

**Lags of single designs.** With $`a \le f`$ far validators and $`a`$ cheaters counted, the holder serves the $`T - a - 1`$ honest peers that lack votes, and it knows which they are. If a peer lacks $`x`$ bytes in a phase, besides a bitmap of $`\lceil N/8 \rceil`$ bytes, the phase lags by $`(T - a - 1)(\lceil N/8 \rceil + x)/r`$. The script takes the worst $`a`$. For lists of stock votes from such a holder, $`x = 3{,}309a`$ in both phases, and finality lags by 57.7 ms at $`N = 100`$ (`lists-final-100`). The fuller model adds the time to send one's own vote to $`N - 1 - a`$ near peers, and verification in batches on 8 cores at the holder and at the peer, in the better of two schedules (check all and then send, or send vote by vote). Its formulas are the function `full` of the script, and at 0.069 ms for one check it gives 61.4 ms (`full-lists-100`). It still measures from $`d`$ and $`3d`$, so it charges BLS nothing for decoding, interpolating and pairing. On one core, threshold BLS takes 7.4 ms to form a certificate from 67 votes and 0.9 ms to check it, in each phase.<sup>[measured](../commonware/sim/costs.txt); the sum [computed](../code/calc/terms/lists_coins_cores.py)</sup>

## 2. Passive wrappers

A *wrapper* sits between the engine and the network on the channels for votes and certificates. It is *passive* if it holds and reads no signing key, seed or journal, learns its own validator's votes only when the engine sends them, and outputs only functions of what it received, public values, its clock and fresh coins of its own, independent of all keys and of all other coins.

**Premise.** The engine keeps rules (a) to (c) and the rule on parents, and accepts a certificate only if it verifies, whatever bytes these channels deliver under whatever sender's name. For Commonware's engine this premise is taken from the code and is not proved.

**Proposition 2.** Take any bound on the failure of safety against adversaries that read these channels and the validators' clocks, and deliver any bytes under any name. It also holds with passive wrappers at all honest validators, when the wrappers' work counts as the adversary's.

*Proof.* Let $`\mathcal{A}`$ attack the system with wrappers. Build $`\mathcal{A}'`$ against the system without them. It runs $`\mathcal{A}`$ and a copy of each wrapper. It feeds a copy with what its engine sends, which $`\mathcal{A}'`$ sees as the network, with what $`\mathcal{A}`$ delivers, with the clock and with fresh coins. It delivers the copy's outputs to the engine or shows them to $`\mathcal{A}`$. If $`\mathcal{A}`$ corrupts a validator, $`\mathcal{A}'`$ does too and adds the copy's state. No input of a wrapper is hidden from $`\mathcal{A}'`$, so the joint distribution of all engines' inputs is the same in both runs. $`\square`$

The bound that Proposition 2 carries over comes from the premise: under it, every accepted list has cover unless a signature has been forged, and who delivered the list makes no difference.

## 3. Relay sets

The relay sets come from a Golomb ruler $`G \subset [0, \ell]`$: $`k`$ integers with distinct differences, such that $`0 \in G`$ and $`2\ell \lt N`$. With the validators numbered after an arbitrary public permutation, validator $`a`$ has the relay set $`\lbrace a + x \bmod N : x \in G \rbrace`$. Within this section, $`\ell`$ denotes the ruler's length, while $`\delta`$ and $`g`$ denote times.

**Lemma 3.** Two relay sets share at most one validator. At $`N = 100`$ and $`k = 8`$, at most 6 relay sets lie inside any 33 validators.

*Proof.* Let the sets of $`a \ne a'`$ share $`a + x = a' + y`$ and $`a + x' = a' + y'`$. Then $`x - y \equiv x' - y' \pmod N`$. Both differences lie in $`[-\ell, \ell]`$ and are not zero, so they are equal as integers, and distinct differences give $`x = x'`$. Add sets one at a time: the $`i`$-th brings at least $`k - (i-1)`$ new validators. Seven sets cover at least $`8 + 7 + \dots + 2 = 35 \gt 33`$. $`\square`$

**Rules.** Let $`b`$ bound the number of relay sets that lie inside any $`f`$ validators (6 in Lemma 3), and let $`g`$ be a grace before a request. A validator that holds a certificate announces its signers. One that hears an announcement and lacks the certificate waits for $`g`$, then asks everyone and names the votes that it holds. It asks again within $`g`$ whenever votes that it is given or fed leave it short. A validator keeps a request until the asker announces the certificate, and answers it again when it is fed a vote or completes the certificate. Three rules answer:

- a validator in signer $`i`$'s relay set gives $`i`$'s vote to an asker that lacks it;
- a holder feeds $`i`$'s vote to $`i`$'s relay set once an asker lacks it;
- a holder completes the list of an asker that lacks at most $`b`$ votes.

[The model](../code/calc/security/_relay_model.py) runs these rules, at $`N = 100`$ on the ruler 0, 1, 3, 7, 12, 20, 30, 44. They form a passive wrapper, so Proposition 2 covers their safety.

**Delivery (sketch).** Let $`\delta \ge g`$ bound a delay after the network has settled. Let an honest $`P`$ announce at time $`\tau`$, and let $`j`$ be honest.

1. By $`\tau + \delta`$ all honest votes of the list and the announcement have reached $`j`$. Its request names them and reaches $`P`$ by $`\tau + 2\delta + g`$.
2. $`P`$ feeds each missing vote, which is a cheater's, to that signer's relay set by $`\tau + 3\delta + g`$.
3. An honest validator of the set passes it to $`j`$ by $`\tau + 4\delta + g`$. This serves all signers but the at most $`b`$ whose sets are wholly corrupt, whenever the corrupt set was chosen.
4. $`j`$ asks again within $`g`$, and $`P`$ completes the list by $`\tau + 6\delta + 2g \le \tau + 8\delta`$.

The time to verify a list must be added to this bound, since a validator may assemble one from votes it holds without asking. The sketch supposes that $`\delta`$ covers the bytes that cheaters can draw, that queues never overflow, and that views progress at a bounded rate, so that no vote, request or certificate is dropped early. The weak point of this rule, and of the rule that pulls single votes, lies in these premises. [Announced lists](../ideas/chain/announced-lists.md#rules-that-fail) compares both with a direct answer from the holder.
