# Progress of a chain on announced lists

[The proof of progress](simplex-progress.md), called the base proof below, is extended here to engines whose certificates travel by [the relay](../specs/certificate-relay.md). Three attacks that stall the chain or leave it to the cheaters are presented, along with the rules that prevent them and timers under which the blocks of live leaders become final. All of what follows uses the model, the notation and rules P1 to P7 of the base proof, and also sections 1 and 6 of [the bounds on delivery](relay-delivery.md).

In Simplex without the relay, a certificate held by a live member reaches all others within one delay, attributed to its sender. Three consequences of this enter the base proof:

- no honest member is blocked;
- a running member is heard;
- a late member receives each certificate.

The first survives under the relay (section 2). With rules 1 to 10 of the relay, the second is lost and the third is weakened, and cheaters can exploit both without end, to stall the chain or to keep its blocks for themselves (section 3). The response to these attacks consists of rules 11 and 12, a duty of the node and longer timers. Progress is proved in sections 4 and 5 under two bounds on delivery, and section 6 carries the result under the weaker bound to epochs and turns. Safety is independent of all of this ([Corollary 5 on lists](simplex-lists.md#3-the-theorem)).

## 1. The model

All live nodes run the relay on the channel of certificates. Votes, blocks, items, attestations and the requests of P7 and (R) use other channels. $`\Delta`$ bounds the delay of all messages, those of the relay included ([what they weigh](relay-draws.md#5-the-bytes-of-a-view)). Let all live members run engine and relay of $`e`$ from a time $`g' \ge g`$ on, let $`t_0 \ge g' + \mathrm{keep}`$, and let $`n`$ count them. Followers are outsiders to the relay, with no bound on their asks, so sections 4 and 5 speak of members. The times $`G`$, $`W`$, $`Q`$, keep and B1 are those of the specification. Write $`\vartheta`$ for the relay's timeout and $`\epsilon`$ for the time in which an engine judges a certificate. The files on draws and on delivery write lat for $`\Delta`$ and $`e`$ for $`\epsilon`$. Certificates *rank* by view, and then as $`\mathsf{N} \lt \mathsf{U} \lt \mathsf{F}`$.

**Delivery.** Fix a time $`B \ge \Delta`$. Let a live member first hold a certificate $`c`$ at $`t \ge t_0`$, or repeat the highest one that it holds.

- **(D1)** By $`t + B`$ each live member holds a certificate of the view and kind of $`c`$, or a finalization at or above its view.
- **(D2)** By $`t + B`$ each live member holds a certificate that ranks at or above $`c`$, and a finalization at or above $`c`$ if $`c`$ is one. This is asked for repeats, and for views above those of all certificates that live members hold at $`t_0`$.

(D1) gives (D2). [The Claim of the specification](../specs/certificate-relay.md#6-progress) gives (D1) with $`B = \mathrm{B1} + \epsilon`$ in runs in which each announcement meets its terms. Against false offers rules 1 to 10 give neither with a fixed $`B`$, since [the wait grows](relay-delivery.md#2-the-theorems) with the certificates that are taken up meanwhile. The turns of rule 11 give (D2) with $`B = \Delta + (N + f)\vartheta + W + 2\Delta + Q + \epsilon`$ by [Theorem 7 on delivery](relay-delivery.md#6-a-chain-that-moves), under the premises of that file with $`g'`$ for its $`g`$ (its proof does not use the first round), and if at each asker the ask $`q`$ of that theorem to the first holder, or to the member that repeats, is not lost and its offer stands. A later holder does not serve, since $`B`$ counts from $`t`$. Corollary 8 there reduces this to bounds on the relay's stores, to credit at this holder and, for a finalization, to places, outside a false print and with $`2(W + Q)`$ more in $`B`$. With $`N - 1`$ in its minimum the proof of Theorem 7 uses premise J only for slots above all held ones and for finalizations above the newest. The limit of 1,024 held slots drops the lowest, so it does not touch these.

| Rule | What the engine or node of a live member does |
|-|-|
| P8 (timers alone) | It nullifies a view only when $`\theta_{\mathrm{l}}`$ or $`\theta_{\mathrm{a}}`$ has run, or once it holds $`\mathsf{U}`$ for it. This is the engine [with skips disabled](https://docs.rs/crate/commonware-consensus/2026.10.0/source/src/simplex/config.rs#40-56). |
| P9 (repair) | (i) It certifies a view only once it also holds the blocks below, down to its newest final block. (ii) Request (a) of P7 also covers each view between its newest finalization and its own for which it holds neither $`\mathsf{N}`$ nor $`\mathsf{U}`$. |
| P10 (repeats) | It blocks nobody for a vote that comes again from its signer, byte for byte. |

Because [the node](../commonware/epochs/src/node.rs) skips a leader after five timeouts of silence, in up to $`N`$ views above its newest finalization, it does not satisfy P8. P9 has no counterpart among its steps. In line with P10, its engine [takes an equal vote as a duplicate](../specs/certificate-relay.md#5-safety-blame-and-bounds).

## 2. No live member is blocked

**Lemma 1.**<sup>proof; [Lean](../lean/ties/Refine/ChainRelay/Main.lean#L81 "Refine.ChainRelay.origin") for the origin of each delivery</sup> Under P10 and duty 1 of the relay, Lemma 1 (e) of the base proof holds outside a further chance $`\mathsf{Adv}^{\mathrm{coll}}_{h}(\mathcal{C}')`$, where $`h`$ is the relay's hash and $`\mathcal{C}'`$ plays the run and compares what live relays hash.

*Proof.* A relay gives its engine certificates and replayed votes, and none of its own messages. A certificate under a live sender came whole on that sender's link, or the sender's engine or the own engine (rule 12) sent it to all, or two strings that are computed from the runs of the two relays share a digest. In all but the last case it passes, as in the base proof. A replayed vote came on its signer's link with the same bytes. $`\square`$

The term is the probability of a collision rather than of a second preimage. When cheaters hand a list to a live holder, they pick their signature in it. To a member that has not checked their vote yet, they show different bytes as that vote. A nullification's text is known beforehand, which means the search can happen before the view. A single colliding pair blocks the holder at each member to which these bytes were shown, and those members are left with $`T - 1`$ voters. With a 32-byte hash, a generic search takes about $`2^{128}`$ calls, or $`2^{85}`$ quantum queries. For the 48-byte block digests the figures are $`2^{192}`$ and $`2^{128}`$. The relay permits a longer hash.

The Lean check on the source of each delivery covers runs in which every message is under $`2^{32}`$ bytes and fewer than $`2^{60}`$ of the relay's actions wait to be taken.<sup>[Lean](../lean/ties/Refine/ChainRelay/Late.lean "Refine.ChainRelay.late")</sup> A run that contains a longer message falls outside it ([the bounds](../lean/BOUNDS.md#s92)).

## 3. Three attacks

Here the relay has its default settings, links are timely, and cheaters send nothing but valid votes and lists. Under these conditions no one is blocked. Rules 1 to 10 are assumed by the propositions.

In [the plays](../commonware/attacks/tests/relay_chain.rs), the crate runs under a toy engine. Apart from request (b), which no attack reaches, that engine obeys P1 to P7. Each play tallies the live leaders' blocks that are final at all live members after three rounds of $`N`$ views. Runs that use whole lists, and runs that carry no marks, are played at the smaller size. The sizes $`N = 100`$, and $`N = 64`$ in row 3, are played in the runs of the two variants, each of which plays the crate as built and with one rule removed.<sup>[measured](../commonware/attacks/tests/relay_chain.rs)</sup>

| Attack | Setting | Without one rule | Rules 1 to 12 | The script also fails |
|-|-|-|-|-|
| unheard | $`N = 28`$; 100, links of 10 ms, timers of 1, 2 and 5 s | rule 12: [none](../commonware/attacks/variants/relay-shown.out), beside 18; 66 of cheaters | all 57; 201 | with no skip, or whole lists |
| kept out | $`N = 25`$; 100, links of 50 ms, $`\theta_{\mathrm{l}}`$ of 1.0; 3.4 s | rule 11: [none](../commonware/attacks/variants/relay-turns-chain.out) | all 51; 201 | at 1.1; 3.5 s, with no marks, or whole lists |
| kept out, with turns spent | $`N = 37`$; 64, $`\theta_{\mathrm{l}}`$ of 1.0; 1.6 s, six rounds | | none | |
| passed over | $`N = 64`$, links of 50 ms, views 45 to 256 | | none, with 207 views certified | under P9, with no marks, or whole lists |

**Proposition 2 (unheard).**<sup>proof</sup> Let engines skip a leader at their entry if it was not heard for $`\theta_{\mathrm{s}}`$, in up to $`N`$ views above their newest finalization. Let $`r\theta_{\mathrm{a}} \gt \theta_{\mathrm{s}} + \Delta + W`$, $`m = \lfloor f/r \rfloor \ge 3`$ and $`\lceil T/m \rceil (\delta + \epsilon) \lt W`$. Then cheaters can keep each block of a live leader from being notarized, while their own blocks become final.

*Proof.* The corrupt members are chosen so that they lead in $`m`$ runs of $`r`$ views. Let $`V`$ be the at most $`\lceil T/m \rceil \le f`$ live leaders up to the next run. In each view of the run $`V`$ is shown the proposal and no block. The other live members form a nullification with the cheaters, or a notarization and a finalization. $`V`$ is handed the nullification or the finalization just before $`\theta_{\mathrm{a}}`$, before a holder answers. So $`V`$ casts no vote, and what it announces is held already and reaches no engine. The last view of the run is nullified $`W`$ earlier, and this list is kept from $`V`$, which cannot rebuild it without the votes of cheaters. The others skip the views that $`V`$ leads in $`\delta + \epsilon`$ each, and no holder answers an ask before $`W`$ has passed. Then $`V`$ is handed all nullifications, and answers for held slots are dropped. A finalization in a view of a cheater renews the room for skips. $`\square`$

This shows that the condition $`\theta_{\mathrm{s}} \gt \theta_{\mathrm{a}} + \sigma`$ does not suffice. For $`\theta_{\mathrm{s}}`$ of five timeouts and $`\theta_{\mathrm{a}}`$ of two, nine cheaters succeed if $`\delta + \epsilon`$ is below 14 ms: at $`N = 28`$ take $`r = m = 3`$, so that $`\lceil 19/3 \rceil = 7`$ skips must fit in $`W = 100`$ ms. During this attack the chain goes on growing, but no post, change or turn of a term arrives.

The attack is ruled out by P8, though each crashed leader then costs $`\theta_{\mathrm{l}}`$. It is also ruled out by rule 12, which sends no bytes and does nothing in calm views. Its trigger is an announcement from a validator from which nothing has arrived on the channel of votes for $`\vartheta`$, and under which the relay has shown nothing for that time. When such an announcement comes in, rule 12 passes the engine a kept certificate under that validator.

**Lemma 3.**<sup>proof</sup> Let (D1) and rule 12 hold, with $`\vartheta \le \theta_{\mathrm{a}}`$ and $`\theta_{\mathrm{s}} \gt 2(\theta_{\mathrm{a}} + B + \Phi)`$, and let all live members have run for $`\Phi + 2\theta_{\mathrm{a}}`$ between $`g`$ and $`t_0`$. Then no live leader counts as silent from $`t_0 + \theta_{\mathrm{a}} + B + \Phi`$ on.

*Proof.* By the proof of Lemma 4 of the base proof a live member $`\ell`$ votes or announces in each span $`s = \Phi + \theta_{\mathrm{a}}`$. An engine that holds a certificate has sent one within $`\Phi + 2\theta_{\mathrm{a}}`$, as new or as a repeat, and its relay keeps one from then on. An announcement that comes after this is shown, or $`\ell`$ was heard within $`\vartheta`$ before, and P5 counts a certificate that the engine holds already. If $`u`$ holds its first certificate at $`x \gt t_0`$, then by (D1) no live member announced between $`t_0`$ and $`x - B`$, so up to then $`\ell`$ sent votes. Hence no gap exceeds $`2s + B + \Delta`$. $`\square`$

**Proposition 4 (kept out).**<sup>proof</sup> Let $`N = 3f + 1 \ge 13`$, let messages between live members take $`\Delta \lt \vartheta - G - \epsilon`$, also by way of cheaters, let each live member have marked all other live members and no cheater at $`g`$, and let $`\theta_{\mathrm{l}} \lt 4\Delta + G + \epsilon + \lfloor f/2 \rfloor \vartheta`$. Then cheaters can have each view nullified, for good.

*Proof.* Answers that are lost before $`g`$ give these marks. In each view $`v`$ cheaters form $`\mathsf{U}_v`$ from the first live votes. They announce it truly to all but the next leader $`\ell`$, before any live member can, and answer the one ask that follows, which clears the mark of the cheater that answers. Of these, $`x = \lfloor (f + 2)/3 \rfloor + 1 \le f - 1`$ members, none of them late in $`v`$ or next to lead after $`\ell`$, get their answer just under a timeout after the ask. So they leave the next view before their timers run out and cast no vote in it, and $`f + 1`$ early votes remain without $`\ell`$.

Cheaters with no mark offer $`\ell`$ false lists that name such members and all cheaters, so that an ask counts as $`(f + x)/T \gt 2/3`$ of a list. Then the first round asks one of them and each later round two, and a third keeps honest offers out. An honest holder is first asked after $`\Delta + G + \lfloor f/2 \rfloor \vartheta`$. A cheater hands $`\ell`$ another list, which the engine takes up just before that answer. So no mark of a live member is cleared, and the proposal comes after $`\theta_{\mathrm{l}}`$. In the $`N - 1 \ge f`$ views before it leads again, $`\ell`$ clears all marks of cheaters. $`\square`$

At $`N = 25`$ the bound is 1.03 s, and at $`N = 100`$ it is 3.43 s.<sup>[computed](../code/calc/chain/relay_progress.py)</sup> Rule 11 goes through the validators one at a time and asks each, irrespective of its mark. The bound becomes smaller but does not disappear.

Under rule 11, each turn whose answer could arrive in time costs the cheaters one more false offer. That offer must come from a cheater whose last turn lies further back than the last turns of all live members. With the members whose answer reaches them late, the cheaters keep this order intact. This late answer comes just after the first ask by turn of such a member, and that ask goes to a live holder whose answer no longer counts. Accordingly $`\lfloor f/2 \rfloor`$ gives way to $`\lfloor (f + 1)/3 \rfloor`$, and the figures become 0.83 and 2.43 s.<sup>sketch; [measured](../commonware/attacks/tests/relay_chain.rs) at $`N = 37`$ and 64; figures [computed](../code/calc/chain/relay_progress.py)</sup> For this reason the timers must increase with $`f`$.

**Proposition 5 (passed over).**<sup>proof</sup> Let the marks be as in Proposition 4, let $`N = 3f + 1`$, $`32\Delta \le \mathrm{keep}`$ and $`f \ge 2\,\mathrm{keep}/\vartheta + 1 = 21`$, and let request (b) of P7 concern the proposal of the own view alone. Then from the first view of a corrupt leader on cheaters can have each view notarized and none finalized, at all timers above $`\mathrm{keep}/8`$.

*Proof.* Cheaters time their votes so that each view takes $`\mathrm{keep}/16`$. In view $`v`$ one live member $`u_v`$ is not shown the votes of cheaters. It is the one other than the next leader that had this role longest ago, so it has the role again after $`2f`$ views at the earliest. The member $`u_{v-1}`$ is still in $`v - 1`$ and casts none, and a corrupt leader sends $`u_v`$ its block and not its vote, so that $`u_v`$ casts none either. So all but $`u_v`$ form $`\mathsf{N}_v`$. False offers on another block fill the rounds of $`u_v`$, one and then two in each, until the holders have announced 16 other lists and keep has passed. They refuse, two or more in each round trip, which marks them later than these cheaters. The search takes 11 timeouts and $`f`$ round trips, fewer than $`19 + f \lt 2f`$ views, so the order is the same when $`u_v`$ has the role again. It leaves $`v`$ on $`\mathsf{N}_{v+1}`$, which it forms from votes. P7 asks for nothing below a certified view, so $`u_v`$ never votes to finalize $`v`$, and $`T - 1`$ votes remain. $`\square`$

Rule 11 does not change this, for three reasons:

- a turn asks a validator only if its goal has stood since the previous turn;
- within $`\mathrm{keep}/16 \lt \vartheta`$ of the first offer of $`\mathsf{N}_v`$, $`\mathsf{N}_{v+1}`$ is held by $`u_v`$;
- no turn reaches a notarization below a held certificate.

The attack is prevented by P9 (ii). An engine that issues request (b) for the proposal of the next view prevents it too, because that proposal needs $`\mathsf{N}_v`$.

## 4. If each certificate comes

Let $`\Phi_N`$ bound the time in which a member gets the highest $`N + 1`$ blocks under a finalization that it holds. Request (c) gives $`(N + 1)\Phi`$, and (F) may give less.

**Theorem 6.**<sup>proof</sup> Let (D1) and P10 hold, and P8 or the premises of Lemma 3. Then Lemma 3 to Corollary 8 of the base proof hold for live members, with $`B`$ for $`\Delta`$ and $`\Phi_N`$ for $`\Phi`$. So $`\theta_{\mathrm{l}} \gt 2B + \Phi_N`$ and $`\theta_{\mathrm{a}} \gt 3B + 2\Phi_N`$ serve.

*Proof.* Lemma 1 keeps live members unblocked, and no live leader is skipped. Where the base proof has a certificate of view $`w`$ arrive within $`\Delta`$, it now arrives within $`B`$, or a finalization $`\mathsf{F}_x`$ with $`x \ge w`$ does. This takes the member above $`w`$, puts its parent at or above $`x`$, and serves finality. One step is new: the block of $`w`$ is no longer asked for under $`\mathsf{N}_w`$. Let it lie under $`\mathsf{F}_x`$, let a live member first hold $`\mathsf{N}_w`$ at $`\eta`$, and let $`w_1`$ be the child of $`w`$ on this path. Live voters of $`w_1`$ had certified $`w`$, and $`\mathsf{U}_{w_1}`$ would share a live signer with $`\mathsf{N}_{w_1}`$, so $`a_{w_1+1} \ge \eta`$. A view above $`w_1`$ that the member $`u`$ leads gets no nullification before $`\eta + \theta_{\mathrm{l}}`$. If there is one at or below $`x`$, it lies on the path, and $`u`$ held the blocks below when it proposed. If not, at most $`N + 1`$ blocks lie from $`x`$ down to $`w`$. $`\square`$

**Corollary 7.**<sup>proof</sup> (a) Let $`v`$ be close with a live leader, and let all members hold the parent's blocks and all certificates under the proposal but $`c_{v-1}`$, which comes within $`B`$. Then $`v`$ is won if $`\theta_{\mathrm{l}} \gt B + \Delta`$ and $`\theta_{\mathrm{a}} \gt B + 2\Delta`$. (b) Let $`f`$ members have crashed before $`t_0`$. Then for views above $`v_0 + 2`$ (D1) holds with $`B = \Delta`$.

*Proof.* (a) The leader proposes by $`a_v + B`$, all vote one delay later, and the votes take one more. (b) Each certificate holds votes of all live members, and they keep these votes. $`\square`$

With $`B = \mathrm{B1} + \epsilon`$, part (a) reproduces the timers of the specification. These timers handle one lone holder, but not a notarization shown late or a false offer.

**Replay.** Let the engine of $`u`$ drop a vote of a live signer for view $`x`$, since it is below $`x - 1`$, and let it enter a view within 2 ms of the vote or certificate that it sends on the way. Rule 10 gives it the vote again when it comes to $`x`$, if the signer has cast at most 15 votes since, and if $`u`$ votes in $`x - 1`$ or sends $`\mathsf{U}_{x-1}`$ or $`\mathsf{F}_{x-1}`$.<sup>proof</sup> At most 16 of 32 places are pinned, and each of these steps raises the view of rule 10 to $`x - 1`$. At two votes a view, fifteen are the rest of view $`x`$ and seven more views. One case is left: $`u`$ has seen two proposals for $`x - 1`$ and certifies it with no vote. So for a lag of up to seven views replay gives Lemma 5 for a live leader that follows a live leader, and it does not lower $`2f + 2`$ to the $`f + 1`$ of Corollary 8 (b).

## 5. If the highest certificate comes

Let (D2) and P8 to P10 hold, and let P5 repeat the highest certificate on which the view can be entered. Now $`v_0`$ is the highest view of a live member at $`t_0`$, views above it are *fresh* and the others *old*, and $`k`$ counts the old views above the lowest view of a newest final block. Only the $`k_{\mathsf{U}}`$ old views that get a nullification have slots, so $`K = 3nk_{\mathsf{U}}`$, and the third slot also closes with a final block in a view as high. The origin counts as view 0. A live member first holds $`\mathsf{N}_v`$ at $`\eta_v`$. A view is *locked* if it never gets $`\mathsf{U}`$. The *top* is the highest view of a live member. Put $`\kappa = N + 2f + 3`$, fix $`\mu \gt \kappa`$, and put $`\Psi = \mu\Phi`$, $`\sigma = 2B + \Phi + \Psi`$ and $`\Lambda = \sigma + \theta_{\mathrm{a}} + \Delta`$. The timers meet

```math
\theta_{\mathrm{l}} \gt 3B + 2\Psi + (N + 1)\Phi, \qquad \theta_{\mathrm{a}} \gt 4B + 2\Psi + (N + 2)\Phi, \qquad \theta_{\mathrm{l}}, \theta_{\mathrm{r}} \le \theta_{\mathrm{a}} .
```

(D2) allows a member to move past a view while lacking its certificate. P8 slows down every view that gets a nullification, so that members come to agree on it before the chain goes further. What members still lack are blocks, which arrive one below the other. P9 (i) keeps a leader from a parent whose blocks it lacks.

**Lemma 8 (slow views).**<sup>proof</sup> (a) $`\mathsf{U}_w`$ exists no sooner than $`a_w + \theta_{\mathrm{l}}`$. (b) If $`w`$ is not locked, the same holds for each certificate above $`w`$. (c) Let $`u`$ have proposed in no view above $`x \ge 1`$ by a time $`t \lt a_{x+1} + \theta_{\mathrm{l}}`$. Then all certificates at $`t`$ have views below $`x + N`$, and the top is at most $`x + N`$.

*Proof.* (a) is P8. (b) The certificate shares a live signer with the first $`\mathsf{U}_w`$, who nullified $`w`$ before. (c) It leads a view $`y`$ with $`x \lt y \le x + N`$. $`\mathsf{N}_y`$ needs its proposal, (a) excludes $`\mathsf{U}_y`$, and Lemma 3 of the base proof excludes higher views. $`\square`$

A member *walks* the path of a notarized view $`x`$ from $`t`$ on if at $`t`$ it holds $`\mathsf{N}_x`$, $`\mathsf{F}_x`$ or a block whose parent is that of $`x`$, or all blocks of the path. A notarized view is *open* while a live member lacks its block and has no final block in a view as high.

**Lemma 9 (walks).**<sup>proof</sup> Let all live members walk one path from $`t`$ on, and let each finalization that exists up to $`t + \Psi`$ lie on this path or above it. Then at $`t + \Psi`$ all hold all its blocks, or $`\mu`$ open views have closed since $`t`$.

*Proof.* Live voters store each block of the path until it is final, so it is served. By (c) a member gets a block within $`\Phi`$ of the one above, so a run of $`j`$ lacking blocks is there by $`t + j\Phi`$. Among the runs of $`\mu`$ or more take one that starts highest. A run of another member that meets its first $`\mu`$ views is shorter than $`\mu`$, or starts no higher. So all hold these blocks by $`t + \mu\Phi`$. $`\square`$

**Lemma 10 (agreement).**<sup>proof</sup> Let $`w`$ be fresh and $`a = a_{w+1}`$. (a) If $`\eta_{w+1} \gt a + 2B`$, then at $`a + 2B`$ all live members hold $`\mathsf{U}_w`$, or all hold $`\mathsf{F}_w`$, or all have held $`\mathsf{N}_w`$ since $`a + B`$. (b) If $`w + 1`$ is not locked, then at $`a + 3B`$ one of these holds, or all hold $`\mathsf{N}_{w+1}`$.

*Proof.* (a) Up to $`a + 2B`$ live members hold no certificate above $`w`$. By (D2) each holds one of view $`w`$ at $`a + B`$, and if one of these is $`\mathsf{U}_w`$ or $`\mathsf{F}_w`$, all hold it $`B`$ later. (b) By Lemma 8 nothing above $`\mathsf{N}_{w+1}`$ exists before $`a + \theta_{\mathrm{l}}`$. $`\square`$

Call it a *loss* if a slot closes, or if $`\mu`$ open views close in a span $`\Psi`$.

**Lemma 11 (a pair).**<sup>proof</sup> Let $`v \ge v_0 + 2`$ and $`v + 1`$ have live leaders. Then a loss comes after $`a_v`$, in views up to $`v + 1`$ and while the top is at most $`v + 1 + N`$. Or a view $`z`$ of the two is won, and all live members take its block by $`a_z + \Lambda`$ and before $`\eta_z + \theta_{\mathrm{l}}`$.

*Proof.* Assume no loss, so each common walk below ends within $`\Psi`$.

*Spread.* Let $`z`$ have a live leader and $`\eta = \eta_z`$, and let no member nullify $`z`$ before $`t_2 = \eta + B + N\Phi + \Psi \lt \eta + \theta_{\mathrm{l}}`$. By $`\eta + B`$ each member holds $`\mathsf{N}_y`$ or $`\mathsf{F}_y`$ with $`y \ge z`$, since no nullification at or above $`z`$ exists yet (Lemma 8 (a)). The path of its first such $`y`$ runs through $`z`$, and $`y \lt z + N`$ by Lemma 8 (c). So it holds the block of $`z`$ by $`\eta + B + N\Phi`$. Then all walk the path of the parent, and by $`t_2`$ all have left $`z`$. A member that lacks a block under $`z`$ cannot propose above it, which bounds the top. By P9 (ii) each has certified $`z`$ by $`t_2 + \Phi`$, or holds a finalization at or above it, and $`z`$ is won. As in Lemma 5 of the base proof a live member holds such a finalization one delay later, and by (D2) all hold one $`B`$ after that. No view above $`z`$ has $`\mathsf{U}`$ yet, so a member held all blocks below the last view that it led, and lacks $`N`$ at most. All take the block by $`\eta + 2B + \Delta + \Psi + (2N + 1)\Phi`$.

*The first view.* If $`\eta_v \le a_v + \sigma`$, then $`t_2 \lt a_v + \theta_{\mathrm{l}}`$ and the spread applies to $`v`$. If not, Lemma 10 (a) and a walk on the path of $`v - 1`$ put all members in $`v`$ by $`a_v + \sigma \le a_{v+1}`$. So $`z = v + 1`$ is close. Let $`a = a_z`$, let $`\ell`$ lead $`z`$, and let $`\eta_z \gt a + \sigma`$, since else the spread applies to $`z`$.

*The proposal* leaves by $`a + \sigma`$. If Lemma 10 (a) gives $`\mathsf{N}_v`$ or $`\mathsf{F}_v`$, all walk the path of $`v`$, and $`\ell`$ ends with parent $`v`$, or has fixed a lower one that it has certified or that lies on this path. If it gives $`\mathsf{U}_v`$, let $`w`$ be the highest view below for which $`\ell`$ lacks $`\mathsf{U}`$ at $`a + 2B`$. For a fresh $`w`$ all walk the path of $`w`$ or $`w + 1`$ already, by Lemma 10 (b). For an old $`w`$ with no notarization, (a) closes a slot. Else let $`w'`$ be the highest view on its path that is locked or final at all members. The views above $`w'`$ have slots, so within $`2\Phi`$ requests (a) and (c) close one, or $`\ell`$ holds $`\mathsf{N}_w`$ and their blocks. By (a) all walk the path of $`w'`$ from $`a + 2B + \Phi`$ on. In each case $`\ell`$ has its parent and the blocks by $`a + \sigma \lt a + \theta_{\mathrm{l}} - \Delta`$. All keep the proposal and its block.

*The votes.* Let $`\ell`$ fix $`p`$ at $`s_0`$, and put $`t_3 = a + \sigma + B + \Phi`$. If $`\eta_z \le t_3`$, then $`t_2 \lt a + \theta_{\mathrm{a}}`$ and the spread applies. Let $`\eta_z \gt t_3`$ and $`p \lt w \lt z`$. For $`w = v`$ all hold $`\mathsf{U}_v`$ by $`s_0 + B`$. For a fresh $`w \lt v`$ take Lemma 10 (b), at a time before $`s_0 - \Psi`$, since $`\ell`$ holds $`\mathsf{U}_{w+1}`$ at $`s_0`$. Had all held $`\mathsf{N}_w`$ or $`\mathsf{N}_{w+1}`$, then $`\ell`$ would have certified it by $`s_0`$, in a span after $`a_v`$ as $`s_0 \ge a_v + \theta_{\mathrm{l}}`$. So all hold $`\mathsf{U}_w`$. For an old $`w`$, (b) brings $`\mathsf{U}_w`$ and closes a slot, or $`\ell`$ has certified $`w`$ after $`s_0`$ and so closed one. Hence by $`t_3`$ all hold $`\mathsf{N}_p`$ or $`\mathsf{F}_p`$ by (b), and by $`t_3 + \Psi`$ the blocks. Then all have voted, and certify one delay later. Or $`\eta_z \le t_3 + \Psi`$, and the spread applies with no second walk, so all leave $`z`$ by $`t_3 + \Psi + B + N\Phi \lt a + \theta_{\mathrm{a}}`$. $`\square`$

**Theorem 12 (an epoch).**<sup>proof</sup> Put $`\zeta = K + \lfloor (k + \kappa K)/(\mu - \kappa) \rfloor`$, $`\Omega = (2f + 3)\Lambda`$ and $`t^\ast = t_0 + 7\Lambda + 5k\Phi + (\zeta + 1)\kappa(\Lambda + \Phi)`$. By $`t^\ast`$ all live members have taken the block of a won view $`z_1 \le v_0 + (\zeta + 1)\kappa`$, and then they take that of a higher won view within each further $`\Omega`$. So $`t_y \le t^\ast + L\Omega`$. Each run of $`N + 3`$ views above $`z_1`$ holds a locked view whose block a live leader proposed.

*Proof.* *Start.* Let $`y \le v_0 + 1`$ be the top. A member that holds $`\mathsf{N}_y`$ leaves $`y`$ within $`(k + 2)\Phi`$. If none does, a member that stays in $`y`$ repeats its highest certificate within $`2\theta_{\mathrm{a}}`$. All hold one as high $`B`$ later, and they get its blocks within $`(k + 2)\Phi`$. Then all nullify $`y`$, or a member comes to hold $`\mathsf{N}_y`$ and leaves as before. So $`a_{v_0+2} \le t_0 + 6\Lambda + 4k\Phi`$.

*Length.* A view $`y \ge v_0 + 2`$ lasts $`\Lambda`$ at most, if walks end within $`\Psi`$. All enter it within $`\sigma`$ and nullify it, or a member holds $`\mathsf{N}_y`$ by then, and $`B`$ later all walk its path or it is passed. Each further $`\Psi`$ closes $`\mu`$ views, so longer walks add $`\Phi`$ at most for each view.

*The first win.* Apply Lemma 11 to the first pair of live leaders above $`v_0 + 1`$, and after each loss to the first pair above the top. Any $`2f + 2`$ views in a row hold such a pair, so the $`j`$-th pair lies at or below $`v_0 + j\kappa`$. At most $`K`$ losses close a slot. If $`i`$ others come, a view closes once, so $`i\mu \le k + (K + i)\kappa`$.

*After a win.* Let all have taken the block of $`z`$ at $`\tau \lt \eta_z + \theta_{\mathrm{l}}`$, with top $`\hat{v}`$. By Lemma 8 (b) the views from $`z`$ to $`\hat{v} - 2`$ are locked. Each member led one of the last $`N`$ of these, or they reach down to $`z`$, so all hold the blocks of the views up to $`\hat{v} - N - 2`$ or $`z`$. Each later path runs through them, so up to view $`\hat{v} + 2f + 1`$ it has at most $`\kappa \lt \mu`$ open views and no old one. So the first pair above $`\hat{v}`$ brings no loss, and it lies within $`2f + 2`$ views. Among $`f + 1`$ locked views in a row one has a live leader, which leaves at most $`3f + 4 \le N + 3`$ views from one such view to the next. $`\square`$

## 6. Epochs, items and turns

**Theorem 13.**<sup>proof</sup> Let the premises of Theorem 12 hold in each epoch, with nodes that run from $`t \ge g`$ on, and let $`t_0`$ lie keep after the last start of a live member in the epoch. Then Lemmas 9 and 10 and Theorem 11 of the base proof hold, with $`t^\ast - t_0 + \mathrm{keep}`$ for $`4\Lambda + (K + 1)\Omega`$ and without (H). In an epoch in step, with $`i = \lfloor (X + Y + \mathrm{keep})/\theta_{\mathrm{l}} \rfloor + 1`$, we have $`k \le v_0 \le \bar{k} = iN + \lfloor \mathrm{keep}/\delta \rfloor + 2`$ and $`k_{\mathsf{U}} \le 2i`$. Take $`\zeta`$ at these bounds. Lemma 12 and Theorem 13 there hold with $`N + 3`$ for $`2f + 2`$, with $`t^\ast + L\Omega`$ as the bound on $`t_y`$, and with

```math
b = \bar{k} + \max\big((\zeta + 1)\kappa,\ \lfloor (X + Y + \rho + \Delta)/\delta \rfloor + 1\big) .
```

*Proof.* Lemmas 9 and 10 use (R), (F) and attestations, which the relay does not carry, and Theorem 11 uses Theorem 7 only for the end of an epoch and for one new block. Before the last member starts, each view that it leads takes $`\theta_{\mathrm{l}}`$, and after it each view takes $`\delta`$ at least. By Lemma 8 (b) each view $`w`$ with a nullification has $`a_{w+2} \ge a_w + \theta_{\mathrm{l}}`$. Views above $`b`$ lie above $`z_1`$, and are entered after all nodes have started, within $`X + Y`$ of the first, and all members have the item. The steps of section 5 hold up to $`t_y`$, so the path of $`y`$ runs through the views that Theorem 12 names. $`\square`$

Hence followers and members of the next epoch can track epochs and turns without any answer from the relay. For the other blocks of an epoch they have no bound.

Under the relay (H) is not kept: announcements go to a node that has not entered an epoch, and it [can lose](../specs/certificate-relay.md#7-where-it-falls-short) them before its engine starts.

Given the premises of Theorem 6, sections 4 and 5 of the base proof hold in the same way, without (H) and with the changes below:

- the full $`K`$ of the base proof is used;
- keep is added to $`X + Y`$ in $`S`$ and $`b`$.

## 7. Sizes and limits

For the table, links are 50 ms, the queue is empty and $`\epsilon = 5`$ ms, and the remaining values follow section 6 of the base proof, with $`\Phi^\ast = 10`$ s.<sup>[computed](../code/calc/chain/relay_progress.py)</sup>

| Theorem | $`B`$ | $`\theta_{\mathrm{l}}`$ above | $`\theta_{\mathrm{a}}`$ above | $`\Omega`$ | least $`L`$ |
|-|-|-|-|-|-|
| 6, at B1, $`\Phi_N = 0.4`$ s and 5 ms a block | 0.18 s | 0.9; 1.3 s | 1.6; 2.4 s | 49; 252 s | |
| 12, $`\Phi = 0.1`$ s, $`\mu = \kappa + 1`$ | 6.9; 26.9 s | 33; 125 s | 40; 152 s | 1,092; 15,351 s | 300,104; 17 million |
| 12, $`\Phi = 0.1`$ s, $`\mu = 2\kappa`$ | the same | 41; 159 s | 48; 186 s | 1,337; 18,829 s | 13,400; 203,540 |
| 12, $`\Phi = 0.4`$ s, $`\mu = 2\kappa`$ | the same | 102; 392 s | 109; 419 s | 3,002; 41,951 s | 13,400; 203,540 |

Each cell gives $`N = 25`$; 100.

Under a rate cheaters can fill the queue. At half of 1 Gbit/s $`Q`$ is then 0.11; 1.76 s at worst, and [premise T on delivery](relay-delivery.md#1-the-model) needs $`\vartheta`$ of 0.26; 1.91 s and keep of 2; 4 s. In the first row $`B`$ becomes 0.29; 1.94 s, the timers lie above 1.2; 4.8 s and 2.0; 7.7 s, and $`\Omega`$ is 60; 859 s. In the other rows $`B`$ becomes 9.0; 256.1 s, since $`\vartheta`$ enters it $`N + f`$ times. The second row then has timers above 39; 813 s and 48; 1,069 s, and $`\Omega`$ of 1,330; 110,234 s. The least $`L`$ moves by about a thousandth at most.<sup>[computed](../code/calc/terms/relay_delivery.py)</sup> With no rate, the default, $`Q`$ is the lateness of a tick, and $`\Delta`$ must hold [the saved asks](relay-draws.md#5-the-bytes-of-a-view) in its place.

- Theorem 12's timers suffice without being tight. As Proposition 4 requires, they increase with $`N`$, and they lie well above the 1 and 2 s of [the simulated chains](../commonware/sim/src/node.rs). No theorem in this file applies to those simulated chains in the presence of false offers.
- The proof that rule 11 gives (D2) takes as a premise that the ask to the first holder, or to the member that repeats, is not lost (section 1). Credit is a premise at share 2. While views are fast, the stores of 16, 64 and 4 places are premises as well. We leave two questions open: progress at the defaults without such a premise, and the least timers between those of Proposition 4 and those of Theorem 12.
- Repeats and P7 are no substitute for delivery. A sender does not send a repeat until it has nullified the view. P7, with (b) restricted to the proposal of the own view, asks for no certificate of this view or of any view above it.
- The propositions prove the attacks for engines that send and ask as P1 to P7 specify. The plays run them on a toy engine of this kind, not on a full one.
- Under P8, each crashed leader costs $`\theta_{\mathrm{l}}`$ in the rows of the specification that have $`f`$ validators off. With (D1), skips can be kept thanks to rule 12. With (D2) by itself, the proof needs P8, since otherwise corrupt leaders could get views nullified more quickly than members come to agree on them.
