# Links inside the engine: two lemmas

This file proves two lemmas about a pool of [Glaze](glaze.md) whose links open inside the engine's session. Glaze opens the links after the engine's final check and protects them with MACs. Here they are the last openings the program makes, which puts them under the final check and makes MACs unnecessary. Lemma M1 presents the layout and the program. Lemma M2 states which values such a pool holds after its first pass, subject to three premises about the session. Lemmas A5 and A7 of the proof of [joined Glaze](glaze-joined.md#4-the-pool) follow both lemmas. By way of those two, M1 and M2 feed into [the bound for Glaze on a long-term engine key](glaze-lasting-bound.md), for pools on session keys. Throughout, corruption is static, the key is dealt and queries are classical.

Glaze is referred to below as *the base*. Its steps and lemmas retain their numbering.

## 1. The program and the premises

From the base we borrow the rows of its Tables 3 and 3b and the terms of [its section on the pool](glaze.md#the-pool-on-the-engine): runs, served runs, the corrupt set $`U^\ast`$, the honest members $`H = S \setminus U^\ast`$ and their least index $`i_0`$. "The engine" means [unaided Moulin's engine](../specs/moulin-unaided-engine.md), taken with [its proof](moulin-unaided-engine.md). Each pool is one session of the engine, with the session's identifier sid, 64 bytes long, as its name. As in the base, a party turns away any pool whose layout goes past the engine's caps.

*The program* is Glaze's with no MAC rows. An attempt takes four plain values $`\mu_k`$, in four ciphertexts that have no pair, and $`E_k`$ does not open under a mask. The openings under twins take rounds 4 to $`n + 1`$. Each pair of members holds *coin pads*, five values modulo $`P`$ for each attempt, one for $`E_k`$ and four for $`\mu_k`$. Both ends derive them from their pair key, sid and the pair, under a label of their own, so that the engine's own pads do not give them. Three rounds and the final check follow. Each of the three runs once and in order, like any round of the engine: the party tests the form of the reply and, in a list, its own entry, the reply enters the session's digest, and a failed test ends the run and erases it.
- *List.* A party adds its coin pads to its shares of $`E_k`$ and $`\mu_k`$, with the sign of the order of the pair, which gives $`\tilde{E}_k^{(i)}`$ and $`\tilde\mu_k^{(i)}`$. It runs Glaze's step 2 on these, with one secret. (This amends the engine's rule on zero-shares.)
- *Toss.* It opens the secret once its own root and commitment stand at its own place in the list. Each secret in the reply, the own one too, must open the commitment at its place, which hashes sid and the member. The toss seed hashes the digest of the public key, the session's digest after List and all secrets. It gives $`\lambda'`$, rotations and shifts as in Glaze.
- *Link.* It sends $`l_k^{(i)} = \tilde\mu_k^{(i)} + \lambda'\tilde{E}_k^{(i)}`$ as the field of openings of the program's last round, with no other pad, and receives the sums $`\ell_k`$.
- *Check.* Toss 2 opens after Link and weighs the links like all opened values. At the pass of the final check the pool is *ready*. A party keeps the padded shares, its link shares, the list, the toss seed and the links, in memory as in the base, and erases its coin pads and all other values of the engine before its next message.

A list is *complete* at the last opening of a secret by $`H`$ on one digest after List. For a value among $`E_k`$ and $`\mu_k`$, the *cheaters' share* is its formula on the names of all parties outside $`H`$ ([the engine's Definition 1](moulin-unaided-engine.md#4-reading-a-run)), minus the coin pads that $`H`$ shares with $`U^\ast`$.

**Premises.** Lemma M2 speaks of a game in which each session with a pass of a served run has three properties.
- (I1) *Shared view.* The members of $`H`$ have all sent the last echo on the same digest and hold the same chain of replies. They therefore hold the same list, toss seed, $`\lambda'`$ and set of links. The list is complete, and the input to the toss seed is fresh at the time it completes.
- (I2) *Coin pads.* For pairs inside $`H`$, the coin pads agree at both ends, are uniform, and are independent of one another and of all other draws. They belong to one sid. Until the first pass, link shares are the only channel through which they show. This is because the game creates an honest leaf at the time it opens, and only a ready pool opens one. The game knows the pads that $`H`$ shares with $`U^\ast`$.
- (I3) *Redraw.* At the first pass the opened values, links included, are all true. The game follows this by redrawing the shares of $`i_0`$ once, with the draw of Lemma U (b) run on this program and on fresh coins. The redraw leaves all opened values and all names other than those of $`i_0`$ as they were. The totals behind the names are fixed at the replies of rounds 1 and 3, and the game knows them when the list completes.

Joined Glaze establishes these for its pool: (I1) from its Lemma A6 and Lemma 8 (b) of the base, (I2) from Lemma F and its Game 1, and (I3) from Lemma C, as its Lemma A6 reads it.

## 2. The lemmas

**Lemma M1 (layout and program).** Glaze's Lemma L holds, with $`2n + 26`$ ciphertexts and $`2n + 26`$ pairs in a full layout. Its Lemma U holds with these items changed: (1) plain values in place of keys and masks of rows; (2) a mask is a twin or a $`\mu_{k,j}`$, read once with the factor $`\pm1`$; (4) is empty; (5) ends with: each link is $`\mu_k + \lambda'E_k`$.<sup>proof; [computed](../code/calc/variants/audited_pool.py) on all pairs $`(K, J)`$ at the chain lengths 12 to 22 other than 15, 17 and 20, with planted faults that fail</sup>

*Proof.* The groups of signs stay, and a ciphertext with no pair adds a zero row to $`\mathsf{B}`$. The value $`\lambda'_jE_k`$ reads sources, their products and results of rounds up to $`n + 1`$, and $`\lambda'`$ is a public factor of the view. Only its link reads $`\mu_{k,j}`$. So the draw of Lemma U (b) chooses the roots and solves each link for its mask, last. $`\square`$

**Lemma M2 (the pool's values).** Under (I1) to (I3), take a session in which a served run passes, and call *past* all that is fixed at its first pass, before the redraw, but for the coin pads of honest pairs and the padded shares of $`H`$.
- (a) Each link is true on the redrawn values. Each honest link share as sent equals $`\tilde\mu_k^{(i)} + \lambda'\tilde{E}_k^{(i)}`$ on them.
- (b) Given the past and these pads, the signs are uniform and independent. So each $`E_k`$ has its stated distribution, whatever the toss and the links.
- (c) The padded shares of $`H`$ sum to the value less the cheaters' share, which is fixed and known to the game when the list completes.
- (d) Given the past and the values, the $`\tilde{E}_k^{(i)}`$ of $`H`$ are uniform among those with this sum.
- (e) With commitments and proofs as in Glaze's Lemma 4, and its step 9 on the padded shares, part (b) of that lemma holds, with its error $`P^{-4}`$ per attempt.<sup>proof; (d) also [computed](../code/calc/variants/audited_pool.py) as a rank</sup>

*Proof.* (a) (I1) and (I3) give one view with true values, and the redraw keeps opened values and all names but those of $`i_0`$. A true link is the sum of the formula over all shares, before and after, so the share of $`i_0`$ keeps its value. (b) is Lemma U (b), which holds by Lemma M1. (c) The totals behind the names are fixed at the replies of rounds 1 and 3, the factors at the reply of round $`n + 1`$, and all of $`H`$ hold these on the digest after List. Pads inside $`H`$ cancel. (d) Let $`(a, \mathbf{b})`$ be the pads of an honest pair for attempt $`k`$, on $`E`$ and on $`\mu`$. By (I2) the past reads them through link shares only. On a history that ends in a pass all of $`H`$ used one $`\lambda'`$, so it reads $`\mathbf{b} + \lambda'a`$ only, and $`a`$ is uniform given this. Signed sums of one value for each pair are uniform on the vectors that sum to zero over $`H`$. (e) The offsets $`(d_0, d')`$ of the cheaters' entries from their share are fixed by (c) before the toss seed is new, and the links are true by (a). The rest of that proof stands. $`\square`$

Honest parties that were shown two tosses leak their pads through their link shares.<sup>[computed](../code/calc/variants/audited_pool.py) as a rank</sup> No harm follows, because such a pool never becomes ready and its pads serve one sid only.

Sums, hidden slots and links reach a party untested, as the engine's theorem allows. A false hidden slot moves the coordinator's names, and with them the cheaters' share of M2 (c), and a false link fails the final check.

## 3. Rules that must not be dropped

- *A mask of its own for each link.* Two links of an attempt under one mask show $`E_k`$, and with it the sum of the honest scores.<sup>[computed](../code/calc/variants/audited_pool.py): no redraw then keeps all openings</sup>
- *The order List, Toss, Link, toss 2.* A cheater that learns $`\lambda'`$ before it lists tailors its share of $`\mu_k`$ to a false share of $`E_k`$. Any link that opens after toss 2 goes unweighed, and the coordinator shifts it.
- *Coin pads apart from the engine's pads.* The engine hides the shares of just one honest party, and its proof passes the streams of its pads to the adversary. With two honest signers and visible pads, one score is visible with no pad on it.
- *Pads under sid, and a name 64 bytes long.* If two pools use the same pads, those pads meet two tosses and thereby show through the link shares. Cheaters have the last word on nonces, so with names 32 bytes long they could aim a name at an old one, with chance $`2^{-12}`$ at $`Q_h = 2^{180}`$ and $`Q_{\rm run} = 2^{64}`$.<sup>[computed](../code/calc/variants/audited_pool.py)</sup>
- *No draw of a ready pool opens.* Each $`E_k`$ that shows reveals the sum of the honest scores of its attempt.

Lemmas M1 and M2 are proved on paper, and no Lean development covers this file. In addition, M1 and M2 (d) are checked by a [script](../code/calc/variants/audited_pool.py).

## 4. Credit

The pool itself is [Glaze's](glaze.md), run on [unaided Moulin's engine](../specs/moulin-unaided-engine.md). Openings that the final check covers follow the sums that tie commitments to a run in [identifiable abort for unaided Moulin](../ideas/test-hidden/moulin-unaided-identify.md#proofs-after-the-final-check).
