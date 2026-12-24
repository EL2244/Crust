# Leaks of a resharing: a wrap and a split run

This page shows that a resharing or key generation which opens its failed runs, and takes its last consent under nothing more than long-term keys, leaks the key if some of these keys leak at a later time. It also offers two rules, either of which closes the leak. Both rules are instances of the principle [open only what is dead](../ideas/across/patterns.md#8-open-only-what-is-dead).

When a run fails, its parties may open it, revealing their seeds so that what went wrong is visible to all. Opening is unsafe whenever an opened run could later be completed. If the last consent of a run is signed under a long-term key, a corrupt coordinator can split a run. It opens the run toward some honest receivers that do not deal, carries it on toward the rest, and learns the points of those receivers from the opened seeds. In the case of interest, these receivers and the corrupt ones together reach the new threshold. If the host keys of those receivers leak at any later time (even after every approval has ended) while the dealers have not yet erased their old shares, the coordinator signs their last consents, collects the dealers' offsets and learns the key (Proposition 1). A key generation built along the same lines falls to the same attack.

The leak is closed by either of two rules under the premises of section 3, among which is one that keeps host keys secret while an approval is open. The first rule has each party hold a *run secret* that it reveals only when it sends its last consent (Theorem 2). By the second, no party opens after signing its first consent (Proposition 3). Corruption is static with the exception of later leaks of host keys, and $`H`$ is treated as a classical random oracle. The bounds bottom out in the unforgeability of the host signatures, collisions of $`H`$ and guesses of 32-byte secrets, and they assume ideal pads.

Section 2 imposes a requirement on how a receiver adds the words of several dealers, since a plausible-looking method of adding them leaks the parity of a key coefficient. Section 4 works through three related leaks: a row that reveals a label key, a correction taken from the coordinator's reply, and a share left behind in a store.

*Words.* The *host* is the machine or program, with its store and all processes on that store, that runs a party.

## 1. The run

We follow one coefficient $`s`$ of $`\mathbf{s}_1`$. A set of $`T`$ dealers holds old shares $`s^{(i)}`$ with $`s = \sum_i L_is^{(i)} \bmod q`$, and the receivers take new shares at threshold $`T'`$. A party may hold both roles, at one place and in one process. All messages pass through the coordinator, and each party has a long-term *host key*, which only signs. A party starts a run only under an *approval* of its application, which names the key, the parties in order, their host keys, which are distinct, their roles and $`T'`$. One approval may allow several runs, and a process takes each step once. Corruption is static, apart from leaks of host keys. $`H`$ is a random oracle, and each use of it and each kind of signature has a label of its own.

1. Each party draws a seed of 32 bytes, which gives through $`H`$ all that it sends before step 3. It sends a first message, with a hash of the seed and a fresh key for each pair seed. The seed of dealer $`i`$ gives a uniform $`\phi_i`$ of degree at most $`T' - 1`$.
2. Dealer $`i`$ sends $`w_{ij} = \phi_i(j) + \pi_{ij} \bmod q`$ for each receiver $`j`$. The seed of either party gives the pad $`\pi_{ij}`$ from the recorded messages. Receiver $`j`$ takes the point $`\Phi(j)`$ of $`\Phi = \sum_i\phi_i`$, and a linear check tests that all points lie on one polynomial of degree at most $`T' - 1`$.
3. After a pass each party signs its *first consent* on its *view*, a hash of the approval, the list of first messages, the replies that go to all parties and a digest of each part that goes to one peer. Both ends of such a part test its digest.
4. A party that holds the first consents of all parties on its own view stores a record of the view, the approval and the list, with its point for a receiver and the offset $`o_i = L_is^{(i)} - \phi_i(0)`$ for a dealer. It erases its seed and signs its *last consent*.
5. A dealer releases $`o_i`$ on the last consents of all parties on its record, with no approval, after any restart and as long as it keeps its old share. Then $`s = \Phi(0) + \sum_io_i`$.

*Leaving.* Until step 4 a run lives in memory, and a party leaves it by a crash, at a deadline on its own clock, by a complaint, when it ends another run on the key or on *Open*. On Open, which the coordinator asks for, it shows its seed. Nothing else shows a seed, and a complaint follows from values that the adversary knows.

*Ending.* A party that holds a record of a run *ends* the run when the coordinator delivers values for the offsets, which it takes untested. In one step it erases its share and all records on this key, leaves with all its processes on the key and, as a receiver, keeps $`\Phi(j)`$ plus the sum of these values as its new share. Shares and records go in this step alone.

## 2. The affine receive

A receiver gets the integer sum $`x`$ of the words of $`\nu`$ dealers and holds the integer sum $`\pi`$ of their pads, each in $`[0, q)`$. A receive is *affine* if it is right on honest sums, a change $`e`$ of the delivered value moves its result by $`e \bmod q`$ whatever the secrets are, and each refusal reads only the delivered value and public parameters. The step that refuses each $`x \ge \nu q`$, and else takes $`(x - \pi) \bmod q`$, is affine.<sup>[Lean](../lean/Obstacles/ReshareLeak/Main.lean#L33 "ReshareLeak.fixed_is_affine") on the pads of two dealers and delivered values under $`P`$</sup> Where words add modulo the prime $`P = 240 \cdot q \cdot 2^{13} + 1`$, the step $`((x - \pi) \bmod^\pm P) \bmod q`$ is right on honest sums and is not affine.<sup>[Lean](../lean/Obstacles/ReshareLeak/Main.lean#L29 "ReshareLeak.faulty_is_not_affine") on delivered values under $`P`$</sup> At 2 of 3 the coordinator and a corrupt dealer aim the sum at $`P/2`$. Then a pass of the check, with the offset that follows it, shows them the parity of a coefficient $`\lvert s\rvert \le \eta`$, unless the honest pad lies within $`\eta`$ of an end of the upper half of $`[0, q)`$.<sup>[Lean](../lean/Obstacles/ReshareLeak/Main.lean#L19 "ReshareLeak.faulty_shows_parity")</sup>

## 3. The split run

Let the coordinator and a set $`C`$ of receivers be corrupt. Let $`O`$ be a set of honest receivers that are not dealers, with $`\lvert C\rvert + \lvert O\rvert \ge T'`$.

**Proposition 1 (late keys).**<sup>proof; [computed](../code/calc/obstacles/key-leak.py) at 2 of 3; [measured](../code/calc/security/attacks-moulin-tracked-resharing.py)</sup> If the host keys of $`O`$ leak at any time while the dealers keep their old shares, also after all approvals have ended, the adversary learns $`s`$.

*Proof.* The coordinator collects all first consents. It sends Open to $`O`$, and the consents to all others, which store and sign. The seeds of $`O`$ give their pads, and the words then give $`\Phi(j)`$ for $`j \in O`$. With the points of $`C`$ these are $`T'`$ points, which fix $`\Phi(0)`$. Once the keys leak, it signs the last consents of $`O`$, and each dealer releases $`o_i`$. ∎

One late key serves beside $`T' - 1`$ corrupt receivers. The same run breaks a key generation of this shape, in which all parties deal and receive, those of $`O`$ too, $`s`$ is $`\Phi(0)`$ plus a public value, a party accepts the key on the last consents of all parties on its record, and all that a party sends later follows from its seed. The points give $`s`$, and the late keys complete the consents on a key that the adversary knows.<sup>proof</sup>

**Two rules.** Say that a party *acts* if it releases an offset or accepts a key.

- *The run secret.* Each party $`j`$ also draws $`\tau_j`$ of 32 bytes, apart from its seed, and adds the pledge $`H(\mathsf{label}, j, \tau_j)`$ of 48 bytes, for its place $`j`$, to its first message. It shows $`\tau_j`$ with its last consent alone, and erases it first when it leaves. A last consent counts only with a preimage of the pledge that the record holds for this party. This costs 80 bytes for each party.
- *No late opening.* A party refuses Open once it has signed its first consent. This costs no bytes.

Under both rules a party signs a first consent only on a list that holds its own first message at its place.

| Premise | Otherwise |
|-|-|
| P1. The host key of an honest party stays secret while an approval that names it is open or may be given, and until each process under such an approval has stored its record or left. | The last attack of this section. |
| P2. Draws are fresh, a running process is not cloned, and an erased value is gone. | One process opens and its clone consents. |
| P3. A pad between honest processes with equal views is a fresh uniform value, which enters only its word and the point of its receiver, and shows only if an end opens. | With no digests of keys and ciphertexts in the view, the coordinator swaps a ciphertext toward an honest dealer and reads its point for an honest receiver. If pads do not name sender and receiver, two honest parties that deal to each other use one pad, and $`w_{12} - w_{21}`$ shows $`\phi_1(2) - \phi_2(1)`$. |

P3 is formulated with ideal pads. Real pair seeds add their hiding advantage to the bounds, times the number of honest pairs.

**Theorem 2 (the run secret).**<sup>proof</sup> Let views and pledges be outputs of 48 bytes of $`H`$, with $`Q_h`$ classical queries, those of honest parties among them. Let honest parties start $`n`$ processes in all, and let $`N_k`$ host keys be honest. Let $`\mathsf{E}`$ be the event that an honest party acts on a record in which the place of an honest $`j`$ holds no first message of a process of $`j`$ with this view, or this process left without storing. Under P1 and P2, whichever host keys leak later,

```math
\Pr[\mathsf{E}] \le N_k\mathsf{Adv}^{\mathsf{EUF}} + Q_h^22^{-385} + nQ_h2^{-256} .
```

So outside $`\mathsf{E}`$ no honest party of an accepted run of key generation opened. For a resharing take also P3, at most $`T' - 1`$ corrupt receivers, an affine receive and a check that shows its verdict alone. Outside $`\mathsf{E}`$ and a query on an unopened seed by anyone but its process, which has chance at most $`nQ_h2^{-256}`$, the values $`\phi_i(0)`$ of the honest dealers of a run on which an honest party acts are uniform and independent, given its old shares and all that each run shows before its step 5. So their offsets show nothing of these shares.

*Proof.* Let honest $`i`$ act, and let $`j`$ be honest. At step 4, $`i`$ checked a first consent of $`j`$ on its own view. By P1 the key of $`j`$ was secret then, so $`j`$ signed it, but for a forgery. But for a collision of $`H`$, a process of $`j`$ then held the same approval and list. So the place of $`j`$ is the same for both, and the pledge in the record of $`i`$ is that of this process. If the process left without storing, $`\tau_j`$ never showed, and nothing else that shows depends on it but through the pledge. A query of another names $`\tau_j`$ with chance $`2^{-256}`$, and another preimage is a collision.

Outside $`\mathsf{E}`$ no honest party of the run opened. With no query on their seeds the honest lines are uniform, and by P3 the words between honest parties are uniform and independent of them. Under an affine receive the point of an honest receiver is the sum of the honest $`\phi_i(j)`$ plus a value that the adversary knows, and refusals and complaints read known values alone. For a corrupt receiver the adversary knows each $`\phi_i(c)`$. The check is linear and the honest sum has degree at most $`T' - 1`$, so the verdict is a function of known values. Of an honest $`\phi_i`$ the adversary thus holds at most $`T' - 1`$ points, none at 0. ∎

**Proposition 3 (no late opening).**<sup>proof</sup> Under P1 and P2, an honest party acts on a record in which the place of an honest $`j`$ holds no first message of a process of $`j`$ with this view, or this process opened, with chance at most $`N_k\mathsf{Adv}^{\mathsf{EUF}} + Q_h^22^{-385}`$, and the second part of Theorem 2 holds outside this event. But a late key signs the last consent of a party that left after its first consent without storing, so dealers release toward a place that holds no share.

*Proof.* As above, a process of $`j`$ signed the first consent on this view. It had not opened, since it leaves on Open, and it refuses Open afterwards. The second paragraph above uses nothing more. Last consents carry no secret of the run, so a leaked key signs them. ∎

The two rules come with different drawbacks. The run secret leaves the dealers of a split run storing $`o_i`$ while the adversary knows $`\phi_i(0)`$, which makes the record equivalent to the old share until it is erased. The ban on late opening rules out replay for any run that, after the first consents, adds a test that only a replay can judge.

*Without the approval in the view* both rules fail, since two honest parties can sign one view under approvals that give them different places. Let $`i`$ run with dealers $`i, k`$ and receivers $`j, m`$, and $`j`$ with dealers $`k, j`$ and receivers $`i, m`$, at $`T = T' = 2`$, with $`k`$ and $`m`$ corrupt. The coordinator lists the first messages of $`i`$, $`j`$, itself and $`m`$. Party $`i`$ takes the signatures of $`j`$ for those of the third place, which the coordinator plays, and releases $`o_i`$. The third and fourth places give $`\phi_i(0)`$, and the old share of $`k`$ then gives $`s`$.

*Without P1* both rules fail, and no opening is needed. The coordinator lists a first message of its own at the place of a receiver $`j`$ that does not deal, with its own pledge and key, plays this place up to step 3 and holds the others there. When the key of $`j`$ leaks, it signs both consents and shows its preimage. Place $`j`$ has then served as a corrupt receiver, which gives $`s`$ beside $`T' - 1`$ others. After the leak it can also start a further run under an open approval. So runs and approvals both need a deadline.

## 4. Three short cases

**Rows that sum to a multiple of a label key.**<sup>proof</sup> In [tracked Moulin](../ideas/test-hidden/moulin-tracked.md) party $`i`$ encrypts its response under $`K_i + \Delta_i`$, and the coordinator learns $`K_i + b\Delta_i`$ for the verdict $`b`$, so only a pass opens. The key $`\Delta_i`$ serves a batch. Each party $`j`$ holds a row, its additive share of $`\Delta_iY`$ for a public $`Y \ne 0`$. If $`i`$ publishes its row beside the others to help identify cheaters, the coordinator divides the sum by $`Y`$, reads $`\Delta_i`$, and opens each rejected response under this key with no corrupt party. So $`i`$ must keep its row and test the total in private.

**An own correction from the reply.**<sup>proof</sup> Party $`g`$ enters a value as $`r_g + d_g`$, with a mask $`r_g`$ under MACs and an opened correction $`d_g`$. Its response opens on a test of $`v = \sum_j\ell(r_j + d_j)`$ for a linear $`\ell`$. Tags under its key vouch for the terms of the others, and it adds its own. Let it take $`d_g`$ from the coordinator's reply, and let the parties compare no digest of their replies. The coordinator sends $`d_g + \delta`$ to $`g`$ alone, does so for each $`g`$, and takes $`\ell(\delta)`$ off each share of $`v`$ that it relays. Tags read the true corrections, so all pass, and each party tests $`v + \ell(\delta)`$. The window of the test has moved by $`\ell(\delta)`$, which the coordinator knows, and responses that the test refuses are released. Where $`v`$ is a score plus an exponential, over the reals and for a Gaussian nonce, a response that is released at $`v`$ [leans toward the key](short-kills.md#5-a-lie-on-a-chosen-attempt), the more the lower $`v`$ lies, with all honest signers read as one. [A shifted value in Graupel](graupel-variants.md#shifting-the-opened-value) is an instance.<sup>proof; [measured](../code/calc/security/attacks-graupel-rejected.py)</sup> A party therefore takes [its own entry](../security/attacks.md#1-the-own-entry-in-a-returned-list) from memory.

**A store.**<sup>proof; [measured](../code/calc/security/attacks-moulin-tracked-resharing.py)</sup> Let a refresh leave one party's old share on its disk. Then the shares of $`T - 1`$ other parties, read before the refresh, and this disk, read after it, are $`T`$ points of the old polynomial. Next let a party keep its share in the clear under a digest or a tag, where a failed load changes nothing. Let a writer who cannot read the file change one byte in place, cause starts and see whether the load passes. It writes each value in turn at one byte. But for a collision the load passes at the true value alone, so at most 256 starts give a byte and restore it, and $`256m`$ starts give a share of $`m`$ bytes. [The definitions](../specs/definitions.md#stores) give the cures.

## What Lean covers

In section 2, and only there, Lean checks that the step rejecting large sums is affine, on the pads of two dealers and delivered values under $`P`$; that the step modulo $`P`$ is not; and that this second step reveals the parity of a coefficient at 2 of 3, after a pass and for all but $`2\eta`$ pads. Propositions 1 and 3, Theorem 2 and the cases of section 4 have proofs on paper.
