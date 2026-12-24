# A dealer's link for earned responses

For Rime with earned responses on small groups, the theorems assume that a dealer delivers each holder's store over an ideal private link. Here we prove that the specification's Ask, Deal and Take may be used in place of that link, including under adaptive corruption and quantum queries. The argument draws on [the key on small groups](rime-earned.md#5-the-key-on-small-groups) and [the deal in bytes](../specs/rime-earned.md#7-keys-on-small-groups).

The specification constructs the link out of what a holder already has, namely an ML-DSA-87 identity key and, per ask, a fresh ML-KEM-1024 link key. The holder signs each ask under its identity key; before accepting the link key, the dealer verifies that signature. Next, the dealer encapsulates to that link key with a coin of its own for each place, pads the store under the shared key and signs. Before filing the store, the holder verifies the dealer's signature.

Theorem 2 shows that, on rows of kind 3 and under the duties (D1) through (D5), the bounds of Table 1 on testable events (section 2) transfer from the ideal link up to an additional term $`\varepsilon_{\rm link}`$. Its components are: forging one of $`g + 1`$ identity keys; for every ask of every holder, breaking ML-KEM-1024 without decapsulation queries or encountering a failing ciphertext; a term $`N^32^{-257}`$ covering failed signatures and pair keys that are zero or equal; and hash terms. The statement applies to static corruption, to adaptive corruption in the theorems listed in part (b), and to both classical and quantum queries. Under static corruption with classical queries, it is valid even when a holder's long-term seed is exposed once the deal has left. The setting has a dealt key and an honest dealer. By Lemma 3, tries almost never fail. Table 3 pairs each rule of the link with the attack it prevents.

## 1. The two games

We write E for [the proof for earned responses](rime-earned.md), P for [the further properties](rime-earned-properties.md), J for [their join](rime-earned-together.md) and G for [the file on the key](glaze-group-keys.md). Steps 1 to 7 are those of the deal in the specification, and K4 is [the dealer of the key](../specs/glaze-groups.md#4-the-dealer). $`C^\ast`$ has $`T - 1`$ places, and the other $`g`$ are the holders. A row is a parameter set.

**The ideal game** $`\mathsf{I}`$ is that of a theorem in Table 1, for a deal. The adversary names a description for a deal that passes (G0), with keys of its choice at all places. On its word, once each earlier one has failed, the dealer makes a *try*: steps 1 to 5 of K4 on 64 uniform bytes $`u`$, the tests of a reader on the record, and Drawn for each party. A try *fails* if one of its draws or tests does. Its *shown values* are the streams of ExpandA, $`\mathbf{t}`$, the verdicts on all its draws and tests, and the places of values that a draw below $`p'`$ refuses. They show as they come, and nothing else does. After a pass no try follows, and the adversary may ask once for the *hand-out*: it gets the record and the stores of $`C^\ast`$, and verifiers get kid. On the word $`i`$, holder $`i`$ files record and store, unless it holds them. All else is as there. $`B_{\mathsf{I}}`$ is the bound of the theorem for one started deal.

**The real game** $`\mathsf{R}`$ draws a long-term seed of 64 bytes for each holder and for the dealer. The adversary names the description with their keys in place, starts Ask, starts tries, brings asks to step 3, before or after a try, and any bytes to Take, and drops link keys. Its moves in signing are those of $`\mathsf{I}`$. The deal *leaves* when a parcel, the record or kid first leaves the dealer. The premises are duties in [section 10 of the specification](../specs/rime-earned.md#10-what-the-caller-must-ensure) or in [its Table 10](../specs/rime-earned.md#7-keys-on-small-groups).

- (D1) A long-term seed serves this description alone. In the context of the link an identity key signs in steps 2 and 5 alone. In other contexts, as for a report on a load, the adversary may have any string signed on a fresh hedge.
- (D2) The fresh bytes of Ask and of a try are uniform, and nobody sees them.
- (D3) The dealer is honest and is never read, cloned or resumed. A try starts only when the one before has failed. Step 5 runs once at most, and no step 3 follows once the deal has left. Before the deal leaves, a try shows only what it shows in $`\mathsf{I}`$, so no part of $`\rho`$, sid or the salt. Classical bounds also hold if these three show.
- (D4) A holder makes at most $`Q_{\rm ask}`$ asks, and a link key stays in the memory of its process.
- (D5) Description and kid travel on the channels that the group trusts, as in $`\mathsf{I}`$.

$`\mathsf{Adv}_{\rm EUF}`$ is for hedged ML-DSA-87 under one key, on pairs of a context and a message, at all signatures of this key. $`\mathsf{Adv}_{\rm CCA}`$ is for ML-KEM-1024 with one key, one challenge and **no decapsulation**, and $`\varepsilon_{\rm kem}`$ is the chance that a fresh ciphertext to a fresh key fails, $`2^{-174}`$ by FIPS 203. A signature fails with chance under $`2^{-256}`$, at the cap on its loop in Appendix C of FIPS 204. A *stop* ends the game as a loss.

## 2. The link

Let $`\mathsf{G}`$ be any game with such a hand-out, of one public record and one secret string $`\mathit{st}_i`$ of public length for each place. Its adversary names did and all keys, and no step reads their secret parts. A holder may test record and string before it files them, and the verdict shows. No step of $`\mathsf{G}`$ calls $`H`$ under ask, parcel or parcel-pad. Let $`\mathsf{G}'`$ draw the identity keys of holders and dealer and have steps 2, 3, 5, 6 and 7 in place of the hand-out, with the signatures in other contexts of (D1). Step 5 runs once at most, after the last step 3, and all runs on *ideal coins*: the seeds of identity keys and link keys, the hedges and the coins $`m_i`$ of step 5 are uniform, independent and read by no other step.

An event $`W`$ of $`\mathsf{G}`$ is *testable* if it needs the hand-out, and a program decides it from the output, the description, the record, the strings $`\mathit{st}_i`$, the messages and states of holders and the calls that J logs. It reads no state of the dealer and nothing else of a try, and in a game with the link no link key and no seed of a key. Its calls count in $`Q_h`$ and $`n`$, as calls of the adversary, and hold no label of enrolment. All wins of E, P and J are testable, and so are collisions, false tags and twins in P and J.

**Lemma 1.** For each adversary $`\mathcal{A}`$ of $`\mathsf{G}'`$ there is an adversary $`\mathcal{B}`$ of $`\mathsf{G}`$, which runs $`\mathcal{A}`$ once, passes its queries on and makes the calls that draw keys, sign, and run steps 2, 3 and 5 and the first test of step 6, such that each testable $`W`$ has

```math
\Pr[W \text{ in } \mathsf{G}'] \le \Pr[W \text{ in } \mathsf{G}] + (g + 1)\mathsf{Adv}_{\rm EUF} + gQ_{\rm ask}(\mathsf{Adv}_{\rm CCA} + \varepsilon_{\rm kem}) + \varepsilon_{\rm eq} + \varepsilon_{\rm pad} .
```

For classical queries $`\varepsilon_{\rm eq}`$ is $`2^{-512}`$ for each pair of calls under ask and parcel, and $`\varepsilon_{\rm pad} = Q_h2^{-256}`$. In [the model of P for quantum queries](rime-earned-properties.md#7-quantum-queries) they are $`\varepsilon_{\rm col}`$ and $`B(1, 256)`$. Any signature scheme serves, and any KEM with shared keys of 32 bytes.<sup>proof</sup>

*Proof.* Each solver below plays the dealer and all holders, knows all strings $`\mathit{st}_i`$, tests $`W`$ and the stops, and programs no input.

*L1, digests.* Stop when two honest calls under ask or parcel return one digest on unlike inputs or labels. This costs $`\varepsilon_{\rm eq}`$, by a union bound or by the rule [Collide](quantum-lift.md#4-the-rules). $`H`$ frames each part with its length, so a digest now fixes its label, did, the place, the key and $`y`$.

*L2, signatures.* Stop when step 3 passes at the place of a holder on a digest that this holder has not signed in this context, or step 6 passes its first test on one that the dealer has not. For each of the $`g + 1`$ keys a forger plants the key, signs through its oracle and puts out the first such pair. So the key $`\mathit{ek}^{(i)}`$ that step 5 takes for a holder $`i`$ is that of one of its asks, old or new. And since step 5 runs once, a process of $`i`$ passes the first test of step 6 only on the one $`y_i`$ of the dealer, and only if its own key is $`\mathit{ek}^{(i)}`$.

*L3, no decapsulation.* Let Take read the shared key $`\mathit{ss}_i`$ from the dealer. The games differ only if, for some holder $`i`$ and ask $`a`$, the secret key of $`a`$ fails on the encapsulation to its public key under $`m_i`$. Link keys and $`m_i`$ may be drawn at the start, independently, so each pair $`(i, a)`$ costs $`\varepsilon_{\rm kem}`$, whichever ask the adversary picks. No step reads a secret link key now.

*L4, shared keys.* For a holder $`i`$ let $`a_i`$ be the number of its first ask with the key $`\mathit{ek}^{(i)}`$. Order the pairs $`(i, a)`$, and at each let step 5 put a uniform string for $`\mathit{ss}_i`$ if $`a_i = a`$. Two neighbours differ only if $`a_i = a`$. A solver plants its key at ask $`a`$ of $`i`$ and, if $`a_i = a`$, its challenge for $`(\mathit{ct}_i, \mathit{ss}_i)`$, which is exact since nothing else reads $`m_i`$. A corrupt place may sign this key as its own, or another ask may have it too. The solver then encapsulates on another coin, with the public key alone.

*L5, pads.* Only the calls of step 5 and Take at $`(\mathit{did}, i, \mathit{ct}_i, \mathit{ss}_i)`$ read $`\mathit{ss}_i`$. An input names its place, so it meets one such key. Stop at a query by another that holds it, or [hide](resets-lift-rime.md#3-steps-on-the-oracles-taken-once) these keys. This costs $`\varepsilon_{\rm pad}`$. The pad of a holder is now a private uniform string with one use. So the game draws the box uniformly, and Take gets $`\mathit{st}_i`$ from the dealer.

*The end.* $`\mathcal{B}`$ draws all keys, hedges and coins, names the description, signs for the holders and runs step 3. At step 5 it asks for the hand-out, forms the parcels of $`C^\ast`$ from their strings and those of holders from uniform boxes, signs, and sends what step 5 sends, also if a signature fails. Where a process passes the first test of step 6, it sends the word $`i`$ and passes the verdict on. Up to a stop, $`\mathcal{A}`$ has the view of the last game, $`W`$ reads the same values, and dropping the stops loses no win. ∎

## 3. The theorem

Put

```math
\begin{aligned}
\varepsilon_{\rm link} &= (g + 1)\mathsf{Adv}_{\rm EUF} + gQ_{\rm ask}(\mathsf{Adv}_{\rm CCA} + \varepsilon_{\rm kem}) + N^32^{-257} + \varepsilon_{\rm hash}, \\
\varepsilon_{\rm hash} &= Q_h2^{-256} + Q_h^22^{-512} \quad \text{for classical queries}, \\
\varepsilon_{\rm hash} &= B(1, 256) + B(g + 1, 512) + 4B(n, 512) + \varepsilon_{\rm col} + n^22^{-512} \quad \text{for quantum queries}.
\end{aligned}
```

| $`B_{\mathsf{I}}`$ for | is the bound of |
|-|-|
| the approval and the released win, classical | Theorem 4 of E |
| quantum queries | Theorem 1 of J |
| the strong form, a void coin, a guard, with either kind of queries | Theorem 1 of J |
| bound sessions | Theorem 3 (a) of J |
| a static set $`C`$ of $`f \lt T - 1`$ corrupt parties | Theorems 2 (c) and 3 (a) of J |

**Table 1.** Bounds for one started deal. [J](rime-earned-together.md#parameter-sets) admits rows 13, 14 and 17 at the integers of the specification. Coin and bound sessions have descriptions of their own, with the same steps of the deal.

**Theorem 2.** Take a row of kind 3 of [the specification](../specs/rime-earned.md#3-rows), or a form of Table 1 on such a row, and (D1) to (D5). Moves on processes in signing leave deals and link keys alone. $`Q_h`$ and $`n`$ also count all calls of enrolment, of the link and of tries, and the other lines in which the specification differs from the proofs are read as [its section 11](../specs/rime-earned.md#11-beside-the-proof) lists them.
- (a) For classical queries, each testable event in $`\mathsf{R}`$ has chance at most $`B_{\mathsf{I}} + \varepsilon_{\rm link}`$, where $`B_{\mathsf{I}}`$ bounds it in $`\mathsf{I}`$, as in Table 1. For a static set $`C`$ of $`f \lt T - 1`$ corrupt parties read $`C`$ for $`C^\ast`$ in both games and $`N - f`$ for $`g`$ in $`\varepsilon_{\rm link}`$.
- (b) *Adaptive corruption.* Let Corrupt also show link keys and the bytes of Ask. Let a party count as corrupted once it breaks (D1), (D2) or (D4), or at a request that would take it past $`Q_{\rm ask}`$ asks. [Theorem A1 and Lemma A2 of P](rime-earned-properties.md#3-adaptive-corruption) and Theorems 2 and 3 (b) of J hold with $`B + \varepsilon_{\rm link}`$ for each static bound $`B`$ in them, for the queries of which they speak, with $`\varepsilon_{\rm link}`$ read at the corrupt set of that bound.
- (c) *Quantum queries.* Part (a) holds in [the model of P](rime-earned-properties.md#7-quantum-queries). The solvers for the link are pointwise.
- (d) *Recorded parcels.* For classical queries, part (a) stands if the long-term seed of a holder shows once the deal has left.

Deals on further descriptions, with seeds of their own, add their bounds.<sup>proof, on the premises of the theorem that gives $`B_{\mathsf{I}}`$</sup>

*Proof of (a).* *The theorems for a deal hold in* $`\mathsf{I}`$. Their games read the keys of a description in (G0), which tests public bytes, in the test that finds the own place, and through did. No step of Load, Keys or a session reads a long-term seed or its keys. The name did enters the key of the deal, whose input also holds $`u`$, the record and values that never show. The hidden strings of [Theorem 5 (b) of G](glaze-group-keys.md#4-the-theorem) and [Theorem H](glaze-groups.md#4-the-theorem) are the bytes and key of the deal, $`\rho`$, seeds of groups, roots, secrets of parts, pair keys and the own keys that hash pair keys. None is a long-term seed, and the lists ask nothing of did.

The test of the record is fixed before the deal, so it joins [the dealer's tests](glaze-groups.md#2-the-steps), which join the win and go in Game 12 (Table 4 of E). A try reads inputs that hold its own bytes, key, $`\rho`$, sid or salt. So later tries do not depend on one that fails, and the games, which run it on real values, may show its shown values, and these three strings too. For the try that passes, did, row and $`C^\ast`$ are fixed when it starts, and no move of the adversary enters it. So each game may draw it and set $`\mathbf{A}`$ and $`\mathbf{t}`$ at this moment. The strings $`\rho`$, sid and salt may show from then on, since the games ask only that no earlier call held them, and the steps below read none of them. The places of refused values do not depend on the values that are taken, so the game draws them apart. A holder with no word is one whose host starts no Load.

*Values that never show.* Drop the dealer's guard and the tests that the own keys stand in the description, which pass on unchanged memory and on keys in place. Drop the tests that fresh bytes, seeds and $`u`$ are not zero and that bytes differ from the seed, and stop at equal bytes in two asks of a holder or in two tries.

*Coins.* Call these strings of 64 bytes *secrets*: the $`g + 1`$ seeds, under the two labels of enrolment, link and deal-bytes, and for each try $`u`$, under deal, and the key of the deal, under deal-draw and deal-shares. Let owners read these labels at their secrets from private tables, and stop at a *hit*, when another call holds a secret in its field or two secrets under one label are equal. Up to a hit this changes nothing. Inputs differ in label, bytes, kind or set, so the seeds of all keys, each $`\mathit{dz} \Vert \mathit{rnd}`$, each $`u`$ and each value Draw are uniform and independent. Draw(4, ·) and Draw(5, ·) have no reader but step 5, which gives the ideal coins. A secret is now read by the stop alone. Charge a hit to the pair of the call that holds the secret and the first call of its owner on it, and equal bytes to the two calls under link or deal-bytes. Each pair of calls then carries one event at most, among these and the digests of L1, of chance $`2^{-512}`$. This sums to $`Q_h^22^{-513}`$, and the dropped tests, three for a call, cost no more. Now drop the stops on seeds and on equal bytes.

*The link.* Stop if a signature of step 5 fails, which costs $`N2^{-256}`$. Let signatures run with no cap, and drop this stop. Nothing of step 5 shows before the deal leaves. So let it take place when the deal leaves, which is after the last step 3. Then Lemma 1 applies, for the game $`\mathsf{G}`$ that is $`\mathsf{I}`$ with private tables at each $`u`$ and key, with the stop at a hit on these, and with the tests of step 6 before a holder files.

*The tests of step 6.* Dealer and holder hold one description and passed (G0), so the tests of a reader give the verdict of step 4. Length, name and tag hold by construction, step 5 of K4 has tested the shares, and Drawn is the same function of the same strings. What is left is that the pair keys of a party are not zero and differ. Nothing reads them before the hand-out, so they fail with chance at most $`\big(\binom{N}{2} + N\binom{N-1}{2}\big)2^{-256}`$, which with the $`N2^{-256}`$ for signatures is under $`N^32^{-257}`$. Stop there, drop the tests, and then drop this stop.

*Back to* $`\mathsf{I}`$. Up to a hit the game is $`\mathsf{I}`$, so drop the tables with their stop. An adversary on one description runs the deals, loads and sessions of other descriptions itself, on seeds and bytes of its own, since a process under another kid reads its own store and values that are free in E, and keyed tags never leave the disk. No step above reads the size of $`C^\ast`$.

*(b)* The adversary $`\mathcal{A}_U`$ of these proofs plays $`\mathsf{R}`$ at $`C^\ast = U`$ (at the guessed $`C`$ for bound sessions) and runs Ask and Take of $`U`$ on real seeds, bytes and link keys. A corruption inside $`U`$, before the deal, while a link key lives or after Take, shows only these values and the store. Each static bound is for a testable event, so (a) or (c) carries it. The counts over sets stay.

*(c)* All games are still, and the steps on values that never show are exact but for $`n^22^{-512}`$. The paragraph on a deal in the proof of Theorem Q of P reads a try that fails from private tables and hides its $`\rho`$, sid and salt, which never show in $`\mathsf{I}`$. So its shown values are data that are drawn ahead, with one distribution for all did, and the rest is the same game for an adversary that holds them as advice. Repeat this for each further failure, and read each advantage at its largest. In the try that passes $`\rho`$ is drawn ahead of the tables, so the game writes the stream at $`\rho`$ at the start, with $`\mathbf{A}`$ at the places that are taken, which is exact. Its $`\mathbf{t}`$ comes from private entries, so games and solvers set it when the try starts.

Now hide the seeds, where an input meets $`g + 1`$ strings. Each $`u`$ is then a private entry, and a try makes a call, so there are at most $`n`$. Hide them, and then the keys, at $`B(n, 512)`$ each. Lemma 1 and the stops on signatures and pair keys follow as above, and neither a stop nor a testable event reads a string that a step hides. Last, take the hiding of the keys and of $`u`$ back, by [the other direction of Never shown](quantum-lift.md#57-values-that-are-never-shown), at the same price. $`\mathcal{B}`$ passes each query on.

*(d)* Under link and deal-bytes take the fresh bytes as the secrets, which never show. Under the labels of enrolment a seed is a secret until it shows, and its private entries become public then. The forger for a holder's key has ended by this time, since no step 3 follows, and all other solvers and $`\mathcal{B}`$ know these entries. ∎

[Corollary W8](rime-earned-premises.md#departures-of-the-specifications) joins this theorem to the other lines in which the specifications differ from the proofs, at the terms that it names and given that the lists are whole.

## 4. A try passes

**Lemma 3.** On a row of kind 3 with $`N \ge 10`$, a try whose $`\rho`$, sid and salt are new fails with chance under $`2^{-101}`$. So a deal has $`Q_g \lt 1 + 2^{-100}`$ in Theorem 4 of E. Its test of the record fails with chance under $`2^{-216}`$.<sup>proof; [computed](../code/calc/variants/earned_deal_terms.py)</sup>

*Proof. Draws.* [Sample](../specs/rime-variants.md#2-the-ml-dsa-87-parameter-set) fails if, in one of 64 strings, the 36 uniform high bits of four among 60 lanes equal their thresholds, so with chance at most $`64\binom{60}{4}2^{-144} \lt 2^{-119}`$. For each party Part takes two draws, the sums take at most $`(N - 1)(g - 1)`$, and Drawn forms four rests at most, of at most 892 draws each. This is under $`2^{17}`$ draws in all.

*Shares and matrix.* Step 5 of K4 fails only if a polynomial of a share or of the top coefficient is zero, each with chance $`p'^{-256}`$. On 298 candidates or more, the least cap in Appendix C of FIPS 204, one of the 56 entries of ExpandA runs short with chance under $`56\binom{298}{43}2^{-430} \lt 2^{-250}`$.

*The record.* The range holds by Power2Round. Let $`r`$ count the roots of $`X^{256} + 1`$ modulo $`q`$ at which all seven polynomials of $`\mathbf{s}_1`$ vanish. Given $`\mathbf{s}`$, a row of $`\mathbf{t}`$ is uniform on a coset of codimension $`r`$, and at most $`\binom{1024}{127}(127 \cdot 2^{13})^{256}`$ rows have under 128 values in $`\mathbf{t}_1`$. So a row fails with chance at most $`2^{-221.4}\,\mathbb{E}q^r`$. Take exact noises $`\pmb{\psi}`$, and fix the draws $`\mathbf{n}_{\lbrace i\rbrace}`$ and the residues $`\mathbf{r}_i`$ of all $`N`$ parties. By the first half of the proof of [Lemma 2 (a) of G](glaze-group-keys.md#3-what-stays-hidden), each coefficient of a part is then an independent discrete Gaussian of variance 8. So the coefficients of $`\mathbf{s}_1`$ are independent, and each residue class modulo $`q`$ has mass at most $`\mu = (1 + 2^{-100})/\sqrt{16\pi N}`$, since all its integers but the one nearest to the centre fit inside the $`2^{-100}`$. On a set of $`k`$ roots the first $`k`$ coefficients modulo $`q`$ map one to one to the values, so all seven polynomials vanish there with chance at most $`\mu^{7k}`$. Expand $`q^r`$ as a product over the roots: $`\mathbb{E}q^r \le (1 + q\mu^7)^{256} \lt 2.2`$. Sum over eight rows, and pass to the real draws by Hölder's inequality, at $`2^{-71.5}`$ for each noise. ∎

## 5. Levels, rules and limits

Setting every advantage to zero gives $`\varepsilon_{\rm link}`$ equal to $`2^{-128}`$ at $`Q_h = 2^{128}`$, which is smaller than the deal's $`2^{-118}`$; the online error stays at $`2^{-124}`$. With quantum queries, the link contributes $`4\mathsf{DQ}2^{-256}`$ in addition to P's $`12\mathsf{DQ}2^{-256}`$. As many as $`g - 1`$ asks per holder bring in no more ML-KEM-1024 terms than a single run of the five rounds.

| 17 of 25, row 14 | gates | depth $`2^{40}`$ | depth $`2^{64}`$ |
|-|-|-|-|
| a deal on an ideal link | +16.4 | +16.3 | +18.2 |
| on this link, at 1; $`2^{10}`$; $`2^{20}`$ asks | +16.4 | +16.3 | +18.2; +17.1; +7.9 |
| the terms of the link alone, at 1; 8; $`2^{10}`$ asks | +55.3; +52.4; +45.4 | +48.2; +46.1; +39.2 | +26.4; +24.6; +17.9 |

**Table 2.** Margins of the approval win in bits beside a stock ML-DSA-65 key, for $`2^{44}`$ attempts of each party, by the programs and stored prices of [the margins](../security/margins.md#reserves).<sup>[estimated](../code/calc/variants/earned_deal_terms.py)</sup> At one ask no margin of rows 13 and 14 moves. The last line reads $`T`$ and $`N`$ alone, so it serves row 17 too. Under the guess of Theorem 2 (b) all lines lose 21.0 bits.

| Rule | Without it, beside $`T - 1`$ stores |
|-|-|
| step 3 tests the signature of each place; an identity key signs nothing else in this context | the network puts a key of its own at the place of a holder, reads this store and has $`T`$ shares |
| a coin for each place | a cheater decrypts the common coin from its own ciphertext, runs Encaps_internal on the key of a holder, and reads this store |
| a link key from fresh bytes, never written | a later read of the key, or of a seed that gives it, opens the recorded parcel |
| a bound on asks | an old ask verifies, so one guess of the 32 bytes $`d`$, from which ML-KEM derives a key pair, is compared with all $`gQ_{\rm ask}`$ public keys at once, and the adversary brings the ask that it has opened; a guess hits $`gQ_{\rm ask}`$ times as often as against one key, so for this search the factor is tight |
| step 6 tests the dealer's signature | the network encapsulates to the public link key and boxes a store of its own under the true record, which loads; the key in the digest is what frees the proof of decapsulations |

**Table 3.** What each rule is for.<sup>proof</sup>

Because approvals are read under kid, [the specification](../specs/rime-earned.md#10-what-the-caller-must-ensure) obliges the host to bind every approval to a single description, in [one of two forms](second-committees-rime-nunatak.md#7-where-the-name-in-an-approval-comes-from). Absent this duty, a hostile group can publish the protected kid, claiming it for itself, and obtain approvals under it.

None of the steps checks the duties that keep $`\rho`$, sid and a try's salt hidden until the deal leaves, or those that keep other strings out of the link's context. [The crate](../code/rime-earned/src/groups/deal.rs) does not treat these three strings as secret in time. Since it signs in this context only in steps 2 and 5, the duty on the context binds any host that holds the seed. The channel delivering kid to verifiers stays an assumption, as the specification assigns it no bytes.

Progress is not guaranteed by the link. An outdated ask, or a restart between Ask and Take, leaves the party concerned without a store. A seed used for [several descriptions](rime-earned-properties.md#61-several-descriptions-on-one-lasting-seed) falls outside (D1), so the theorem covering it continues to rely on the ideal link. Faults inside the deal are treated as a corruption of the dealer. A solver receives what failed tries reveal as advice, and that advice reads no instance.

Time is outside the model. Take may nonetheless reveal [the test that refuses](order-of-tests.md#3-dealt-keys), because the signature is verified before the box is opened. If timing exposes [the rejected tries of the signer](signer-tries.md#4-in-the-proof-of-a-design), then $`\mathsf{Adv}_{\rm EUF}`$ is the one from Corollary 2 there, subject to the five premises of that section, and the deal is deemed to have left from the signer's first call in step 5.
