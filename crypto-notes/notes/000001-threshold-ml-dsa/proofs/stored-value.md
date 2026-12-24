# The stored value on helpers: the identity and the forms that use it

Here we prove an identity for the stored value $`\mathbf{V}`$ and use it to derive a late form of the three-helper protocol. Section 2 states the identity (Lemma 1) with its proof, together with Lemma 2 and the probability that the rows of $`\mathbf{A}`$ used to solve for the response are invertible. These results are used by [Serac for outside signers](outside-serac.md), the layer through which [Frazil for outside signers](outside-tables.md) signs, and by [outside helpers on cores](stored-value-cores.md). Section 3 sets out the steps and inputs of the late form, of two further forms on three helpers (early, and with no $`\mathbf{V}`$) and of the form ahead on packed helpers. Section 4 lists the attacks that their rules prevent. In the late form the coordinator finishes each attempt using the signers' subkeys and five polynomials of each $`\psi'_j`$, and recovers the response by means of the identity. Consequently the lock no longer requires both vectors to be sent in full.

We start from form P of [Nunatak by three helpers](nunatak-helpers.md), hereafter [3H]. Whatever is left unspecified here, key generation included, is as in [3H]. Section 2 also states the identity in the circuit of [helped Gyre](gyre-helped.md), hereafter [HG], on which the form ahead is built. For the late form and the form ahead, the security argument under the assumptions of section 1 is given as [a sketch on the idea page](../ideas/test-opened/stored-value.md#security).

## 1. Assumptions

$`H`$ and ExpandA are arbitrary fixed functions. The games **stock** and **mask** and the sum $`\varepsilon(\mathbf{A})`$ are those of the base files, so the core stands on rung 2, and the small mean of $`\varepsilon`$ is a premise for SHAKE128. On ML-DSA-65's own instance the count of terms is a loss, of 65.6 bits for three terms at $`2^{64}`$ attempts, and of 66 for the four terms of the form ahead. At the masks' own widths, which is rung 3, the margins on three helpers are those of [the base](nunatak.md#14-the-theorem), counted over attempts that take a message. In the form ahead the fourth term takes 0.4 bit from the margin of [HG], and the count runs over slots that are handed off. The machinery is that of [3H], and of [HG] in the form ahead (rung 1). Corruption is static. $`\mathsf{G}`$ is a hash apart from $`H`$, read as a random oracle with classical calls. In the late form the argument sets it at more points than [3H] does: at the hidden seed of the high bits, at the hidden subkey of each honest signer that sends it, and at the two hidden seeds of a true release. It sets streams of residues through the sampler by rejection. The estimate of [3H] for quantum calls does not carry over to this form, since subkeys of 32 bytes hold the term for $`\mathsf{G}`$ near $`2Q_g2^{-128}`$ at $`Q_g`$ calls, in any field.

## 2. The identity

Put $`G = 2\gamma_2`$, so that $`16G \equiv -1`$, and $`\mathbf{p}(\mathbf{g}) = \mathbf{A}(2\mathbf{g} + \mathbf{1}) + 8G`$, where $`\mathbf{1}`$ has all coefficients 1. All congruences are modulo $`q`$. In Nunatak's notation put, for each piece $`J`$,

```math
\mathbf{V}_J = 16\mathbf{m}'_J + \mathbf{u}'_J - 2\mathbf{A}(8\mathbf{m}_J + \mathbf{u}_J), \qquad \mathbf{V} = \mathbf{V}_A + \mathbf{V}_B + \mathbf{V}_C .
```

In the circuit of [HG] let $`\mathbf{l} = \xi \bmod 8`$, and put $`\mathbf{V} = 16\mathbf{m}' + u - 2\mathbf{A}(8\mathbf{m} + \mathbf{l})`$ and $`\mathbf{g} = 0`$. This is [the stored value](dealt-wrap.md#2-the-game-with-a-stored-value) with one more term, the low digit of the nonce.

**Lemma 1.** $`\xi'_J \equiv 2\mathbf{A}\xi_J + \mathbf{V}_J + [J{=}C]\mathbf{p}(\mathbf{g})`$, and in [HG] $`\mathbf{x} \equiv 2\mathbf{A}\xi + \mathbf{V} + \mathbf{p}(0)`$. So for each $`c`$, whether or not the response wraps,

```math
\psi' \equiv 2\mathbf{A}\psi - 16c\mathbf{t} + \mathbf{p}(\mathbf{g}) + \mathbf{V} .
```

*Proof.* $`8\mathbf{Y}_J + \mathbf{u}_J = X_J \equiv \xi_J`$ gives $`16\mathbf{AY}_J \equiv 2\mathbf{A}(\xi_J - \mathbf{u}_J)`$, and $`-16(2G\mathbf{g} + G) \equiv 2\mathbf{g} + \mathbf{1}`$. In [HG], $`8(\mathbf{y}_0 + Y_0) + \mathbf{l} = \xi`$ with $`Y_0 = G`$, and $`16\gamma_2 = 8G`$. Then put $`\xi \equiv \psi - 8c\mathbf{s}_1`$ and $`\mathbf{As}_1 + \mathbf{s}_2 = \mathbf{t}`$. □<sup>[Lean](../lean/StagedHelpers/Statement/Identity.lean "StagedHelpers.identity'") for three pieces</sup>

**Lemma 2.** Replace $`\mathbf{Am}_J - \mathbf{m}'_J`$ by a uniform vector. Then $`(\mathbf{w}_1, \mathbf{V}_J)`$ is uniform and independent of $`X_J`$, given $`\mathbf{g}`$ and the other two pieces. In [HG], $`(\mathbf{w}_1, \mathbf{V}, \xi)`$ is uniform given the opened value $`D`$ of that file.

*Proof.* The proof of [Nunatak's Lemma 4](nunatak.md#13-an-accepted-attempt-is-a-stock-signature) shows this for $`(\mathbf{w}_1, \xi'_J)`$, and Lemma 2 of [HG] for $`(\mathbf{w}_1, \mathbf{x}, \xi)`$. Given the nonce, Lemma 1 makes $`\mathbf{V}_J`$ a shift of $`\xi'_J`$, and $`\mathbf{V}`$ a shift of $`\mathbf{x}`$. □<sup>[Lean](../lean/StagedHelpers/Statement/Identity.lean "StagedHelpers.storedHides'") on three helpers, for the sum $`\mathbf{V}`$</sup>

Three consequences follow; together they determine when $`\mathbf{V}`$ may be opened.

1. *The four values $`\mathbf{w}_1, \psi, \psi', \mathbf{V}`$ may show together,* since the last is a function of the others. In the dealt wrap they may not: its response lives modulo $`M`$, and a wrap by $`M`$ is not zero modulo $`q`$. Here a wrap shows only in the low digit, which $`\mathbf{V}`$ hides inside its sample. With the digit left out, $`\psi' - 2\mathbf{A}\psi - \mathbf{V}`$ shows $`\mathbf{A}`$ times the digits, and so each wrap.
2. $`\mathbf{V}`$ *and $`\psi'`$ together determine $`\psi`$.* One can recover $`\psi`$ from five polynomials of $`2\mathbf{A}\psi`$ whenever the matching five rows of $`\mathbf{A}`$ are invertible at every one of the 256 slots.<sup>[Lean](../lean/StagedHelpers/Statement/Identity.lean "StagedHelpers.solves'")</sup> If the matrix is uniform, a fixed set of five rows is singular at a given slot with probability about $`1/q`$, and hence fails with probability about $`256/q \approx 3 \cdot 10^{-5}`$. Up to much smaller terms, all six choices fail only when the six rows together have rank below five at some slot, an event of probability about $`256/q^2 \approx 4 \cdot 10^{-12}`$.<sup>[computed](../code/calc/variants/stored_value_costs.py)</sup> This affects progress only; a signer can always send $`\psi`$ itself.
3. *So $`\mathbf{V}`$ and any bit of $`\psi'`$ together carry information about the nonce.* A nonce may be reused only if no earlier attempt with that nonce ever has its $`\mathbf{V}`$ opened.

None of the helpers knows $`\mathbf{V}`$ or needs to. It depends linearly on values known to pairs of helpers, or on shared values. No tag or check is required for it, because the locks of both base designs already cover the correct value of $`\psi'`$. An incorrect part of $`\mathbf{V}`$ is equivalent to an incorrect $`\psi'`$ and fails to open the locks.

## 3. Three helpers, with the stored value late

Setting, lasting state, registration, requests, tokens, keys, covers and rules of use are those of [3H], sections 2 to 4. The request also names the *form*: this section (*late*), the *early* form below, or the form *with no* $`\mathbf{V}`$. Each has a value of its own, which no form of another file takes. The form with no $`\mathbf{V}`$ keeps the streams $`[\xi']`$ and their corrections in the hand-off, and has $`\tilde{\mathbf{w}}_1`$ and the verdicts as below, no rows for $`\mathbf{e}`$ and no subkeys. It takes the steps below with $`\psi'_j = \xi'_j + 16c\mathbf{As}_{1,j}`$, where step 3 sends bits of $`\psi_j`$ and the coordinator's $`\psi'_0`$ is $`2\mathbf{A}\psi_0 - 16c\mathbf{t}`$ plus the corrections of $`\xi'`$. Each helper, $`D`$ included, and each signer hashes the request itself and reads the form from it, so $`\mathsf{rid}`$ fixes the form. A signer runs only the steps of this form on the batch, and holds a nonce as free only for its form. A named nonce needs an old request of the same form. Let $`\alpha`$ be the name of an attempt. The *name of a nonce* is the $`\mathsf{rid}`$ of the batch that made it, with its number. Each input of $`F`$ and $`\mathsf{G}`$ names its use, and the attempt or nonce that it serves.

**Pieces.** For all three pieces, $`R^\eta_J = [R^\eta]_J \in \mathbb{F}`$ and $`\eta_J = \mathsf{G}(\eta, \mathsf{rid}, \alpha, J, R^\eta_J) \in \mathbb{Z}_{16}^{1536}`$. The engine takes $`\eta_A`$ and $`\eta_B`$. Signer $`j`$ has a *subkey* $`\varkappa_{j,J}`$ with the holders of $`J`$, the 32 bytes $`F(k_{j,J}; \mathsf{rid}, \mathsf{V}, \alpha)`$, which no stream reads. Put $`\mathbf{V}_{j,J} = \mathsf{G}(\mathsf{V}, \mathsf{rid}, \alpha, j, J, \varkappa_{j,J}) \in \mathbb{Z}_q^{1536}`$ and $`[\mathbf{V}]_J = \sum_{j \in S}\mathbf{V}_{j,J}`$. The vector $`x_J \in \mathbb{F}^{259}`$ holds $`\langle\!\langle \xi_J, \xi'_J \rangle\!\rangle`$ and three more elements, $`R^\eta_J`$ at the place of $`J`$ and zero at the other two. The keys $`K^J`$ have 259 elements.

**The hand-off.** Its second row gives way to three values for each attempt: $`\mathbf{V}_A + \mathbf{V}_B - [\mathbf{V}]_A - [\mathbf{V}]_B`$ from $`D`$, in its one message, and $`\mathbf{V}_C - [\mathbf{V}]_C`$ and $`\tilde{\mathbf{w}}_1 = \hat{\mathbf{w}}_1 + \eta_C \bmod 16`$ from one evaluator, after its verdict. Each evaluator forms all $`\tilde{\mathbf{w}}_1`$ of the batch itself, and its verdict for $`j`$ is the PRF value on $`\mathsf{rid}`$ and $`\mathsf{Hash}`$ of these $`\tilde{\mathbf{w}}_1`$ in order. A signer takes the list of $`\tilde{\mathbf{w}}_1`$ with both verdicts, tests them on this list, and keeps it. Its shares are $`\xi_j`$ and $`\mathbf{s}_{1,j}`$ as there, and $`\mathbf{V}_j = \sum_J\mathbf{V}_{j,J}`$.

**Signing.** A prime marks what a signer was told. An attempt is *open* from step 1 until it is closed.

1. $`j`$ takes an approved $`M'`$ for an unused attempt. It refuses a spent nonce, and closes any other attempt on the nonce that has taken a message, in all batches. It sends $`[R^\eta]_{j,J}`$ for the three $`J`$.
2. On $`R' \in \mathbb{F}^3`$ it puts $`\mathbf{w}_1 = \tilde{\mathbf{w}}_1 - \sum_J\mathsf{G}(\eta, \mathsf{rid}, \alpha, J, R'_J)`$, computes $`c`$, and writes $`R'`$ and $`c`$ into its record, once. These fix $`\psi_j = \xi_j + 8c\mathbf{s}_{1,j}`$ and $`\psi'_j = 2\mathbf{A}\psi_j + \mathbf{V}_j`$, read in $`[0, q)`$. While the attempt is open it sends any bits of $`\psi'_j`$ that it is asked for.
3. On request, after step 2 and while the attempt is open, it marks the nonce spent for this attempt. Only then does it send, as asked, its three subkeys and any bits of $`\psi_j`$.
4. On $`(\psi, \psi')`$ in $`[0, q)`$ it refuses unless it has taken step 3 on this attempt. In both cases it closes the attempt. If (T1) to (T3) pass, it puts $`x' = (\langle\!\langle \psi, \psi' \rangle\!\rangle, R')`$ and $`\delta = \mathsf{Hash}(\mathsf{rid}, \alpha, M', R', \psi', \psi)`$, and sends the six values of step 4 in [3H]. The approval ends.
5. As there.

**The record** of an attempt holds $`\mathsf{rid}`$, $`\alpha`$, the form, its entry of the list, the name of its nonce, its approval with $`M'`$, then $`R'`$, $`\mathbf{w}_1`$ and $`c`$, and the last step taken. A request for bits names the attempt, the vector and the positions. The signer reads all else from the record, so a repeat gives the same bits. Marks are kept under the name of the nonce. A mark holds $`(\mathsf{rid}, \alpha)`$ of the attempt that set it, and steps 3 and 4 refuse any other. The signer tests and moves record and mark in one act before a message leaves. Steps 1 and 4 and the reply of step 2 are taken once. It may close an attempt at any time, and a closed attempt answers no later request. The nonce of a closed attempt stays free if step 3 was not taken. On a timeout the nonce may also be dropped, as in [3H]. Attempts on distinct nonces may run side by side, so step 1 of one may travel with any step of another. Records and marks live in memory, and a restart loses all batches, as there.

**The coordinator** holds $`\psi_0 = 8c`$ times the corrections of $`\mathbf{s}_1`$, and $`\psi'_0 = 2\mathbf{A}\psi_0 + \mathbf{p}(\mathbf{g}) - 16c\mathbf{t}`$ plus both corrections of $`\mathbf{V}`$. Then $`\psi = \psi_0 + \sum_j\psi_j`$ and $`\psi' = \psi'_0 + \sum_j\psi'_j`$. It asks for top bits in stages, as in [the dealt wrap](dealt-wrap.md#6-the-low-part-first), and leaves the attempt where a sum lies inside the arc that (T1) refuses. Otherwise it asks for step 3, with the subkeys and the rest of five polynomials of each $`\psi'_j`$. It removes the pads, solves for $`\psi`$, forms the sixth polynomial by Lemma 1, and goes to step 4 if the test passes. No signer tests these bits. A wrong guess or a false bit wastes an attempt or a nonce.

In **the early form**, $`\mathbf{V}`$ is opened with $`\mathbf{w}_1`$. Helpers and signers reject any request that places two attempts on a single nonce or refers to an old one. In the hand-off, $`\mathsf{G}(\mathsf{V}, \mathsf{rid}, \alpha, J, R^\eta_J)`$ takes the place of $`[\mathbf{V}]_J`$. This leaves no subkeys, and the seeds of step 1 open these pads. Step 1 records the nonce as spent on this attempt. Step 3 falls away: once $`c`$ is fixed the signer sends any bits of $`\psi_j`$ and $`2\mathbf{A}\psi_j`$, and step 4 requires step 2.

**The form ahead** uses the packed helpers of [HG], in which a single point is shared by several attempts and no seed opens any one of them in isolation. *The base* consists of [HG] with short masks, namely its section 2, [its specification](../specs/gyre-helped.md) and those rows of [its Tables A to D](gyre-helped.md#9-inputs-of-the-forms-with-no-code) that apply to every form. All steps and tests of the base are kept, except for the following changes.

- *Form.* **The committee of a key designates this form by a dedicated word, *ahead*, so that $`\mathsf{kid}`$ fixes it. Each party reads the form from its key and never from a task, request or reply.** It is combined with no other form of [HG]. **No nonce of such a key is used for a second attempt. A helper accepts no donor and no vouch and retains no old point, and a signer issues no vouch.** Points $`\mathbf{V}(a)`$ on a reused nonce, as in [the reuse of nonces in HG](gyre-helped.md#7-reuse-of-nonces), reveal the key.
- *Hand-off.* Each sender $`a`$ hands off, for each group, its *bare point* $`\mathbf{V}(a) = \mathbf{x}(a) - 2\mathbf{A}\xi(a) - \mathbf{p}(0)`$ instead of $`\mathbf{x}`$, without any stream or MAC, which makes $`\mathbf{V}`$ public before the message. **A sender computes this point only from the points of $`\xi`$ and $`\mathbf{x}`$ that the batch issued at the degree $`D_0`$ of [HG], taking $`\mathbf{A}`$ from the record of its key, and sends it only in the act that sends its values and MACs.** A point of higher degree reveals more than the slots, and any other matrix leaves $`\mathbf{x}`$ in it. The coordinator reads any $`D_0 + 1`$ of these points. **The tags $`\tau_i`$ continue to read the points of $`E`$, $`\xi`$ and** $`\mathbf{x}`$. Otherwise a false $`\psi`$ or $`\psi'`$ opens the masks.
- *Round 2.* Round 1 creates a record in memory holding $`\mathsf{lab}`$, group, slot, $`M'`$ and $`d_1`$. **A signer accepts the reply $`E^\ast`$ only once.** In a single act, before any bit is sent, it computes $`c^\ast`$ and $`d_2`$ from this reply and the record and writes all three. These determine $`\tilde\psi_j`$, which is its share of $`\psi(c^\ast)`$ plus its mask on $`d_2`$. A request for bits specifies the attempt, the vector and the positions. **The signer takes everything else from the record**, because bits under two challenges on one nonce reveal the key. **It sends bits of $`\tilde\psi_j`$ and of $`2\mathbf{A}\tilde\psi_j`$ and of no other vector**, since the shares of $`\xi`$ alongside $`\psi`$ expose $`8c\mathbf{s}_1`$. The reply $`(\psi^\ast, \psi'^\ast)`$ is accepted only once, closes the round and is included in $`d_3`$. Round 3, including Test and the locks, is as in the base. Following Table D of [HG], **a signer rejects any reply containing a value outside** $`[0, q)`$, because adding $`q`$ to the last element of $`E^\ast`$ keeps it within 23 bits and opens $`\mathbf{m}`$ on a false $`\mathbf{w}_1`$.
- *The coordinator* interpolates $`\mathbf{V}`$ at the slot, adds $`\mathbf{p}(0) - 16c\mathbf{t}`$ and $`2\mathbf{A}`$ times its own share of $`\xi`$, and requests top bits in stages as above, without subkeys or step 3. It abandons the attempt if a sum falls inside the arc refused by (T1) or (T2) of [HG]. **It outputs a triple only if Verify accepts it.**

**Inputs.** Tables A and B list the steps of the three forms on three helpers, and Table C those of the form ahead, in [the readings of the definitions](../specs/definitions.md#descriptions-inputs-and-parameter-sets). On three helpers, runs, registration, stores and reports are those of Table A of [3H]. [The specification](../specs/stored-value.md) makes the tests of the late form. It also closes all open attempts of an approval at a refusal and at a release, and caps the starts under it. These only refuse more.

**Table A.** A batch. Steps come again and refusals act as in Table B of [3H].

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| helper: settings | $`T`$, the forms that the key serves | trusted | its caller; forms of the list above; it notes the least $`T`$, as in the base |
| tests on a plan, at a helper | form | picked | a form of its settings; its store notes no part $`\mathbf{d}`$ of the key that the signers hold beside the three pieces, since these forms add none back |
| | early: named nonces, place for each attempt | tested | no named nonce, and no place twice; a signer tests this too, at open |
| | all other fields | as the base | the first five rows of Table B of [3H] |
| $`D`$: deal; evaluator: open, begin, exchange | request, fresh values, old requests, $`\mathbf{g}`$, tokens, parts, messages of the peer | as the base | Table B of [3H]; the pool of an old request holds its form |
| $`D`$: deal; evaluator: hand off | none | formed | pieces, $`x_J`$, keys, pads and rows from the form of the request, $`\mathsf{rid}`$, $`\alpha`$, the name of each nonce, the pair keys, the seeds that the tests matched, its pieces of the key with $`\rho`$ and $`\mathbf{t}`$, and $`\mathbf{g}`$ and $`\hat{\mathbf{w}}_1`$ of the exchange or of the tokens that passed; all that an evaluator hands off, the list among it, leaves after *deliver* only |
| signer: open | a part $`\mathbf{d}`$ at the signers | formed | none; it refuses a plan that names one, and these forms read no $`\mathbf{d}`$ |
| | all other fields of the plan | as the base | Table B of [3H] |
| signer: accept | request; list of $`\tilde{\mathbf{w}}_1`$, both verdicts | as the base | Table B of [3H]; the list has one entry for each attempt, in $`[0, 16)`$, and both verdicts read $`\mathsf{rid}`$ and $`\mathsf{Hash}`$ of the list, which each evaluator forms itself; only this act writes records, each with the form of the request and its entry of the list |

**Table B.** Signing. Each request names an attempt of a batch that the signer holds, and the form is read from the record. A refusal in step 4 closes the attempt, and each other refusal changes nothing. Asks and step 3 may come again.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| approve | context, message, public key, fingerprints | as the base | Table C of [3H] |
| 1 | attempt, approval | as the base | the same; it closes each other open attempt on this nonce, and in the early form it marks the nonce spent |
| | $`[R^\eta]_{j,J}`$ | formed | under $`\mathsf{rid}`$ and $`\alpha`$ |
| 2 | attempt | picked | open, with no $`c`$ yet |
| | $`R'`$ | tested | three elements of $`\mathbb{F}`$, each coefficient in $`[0, q)`$ |
| | $`\mathbf{w}_1`$, $`\mu`$, $`c`$ | formed | from $`R'`$, the entry of the list, $`\mathit{tr}`$ of the batch and $`M'`$ of the approval |
| ask for bits | attempt | picked | open, with $`c`$ |
| | vector | picked | late and no $`\mathbf{V}`$: $`\psi'_j`$, and $`\psi_j`$ once step 3 is taken on this attempt; early: $`\psi_j`$ or $`2\mathbf{A}\psi_j`$; no other |
| | positions | tested | any number of places of this vector, in any order, each with bits among the 23 of a value in $`[0, q)`$ |
| | $`c`$, the values of the vector | formed | from the record and its seeds |
| 3, in all forms but the early one | attempt | picked | open, with $`c`$; its nonce is held as free or has the mark of this attempt |
| | subkeys (late) | formed | under $`\mathsf{rid}`$ and $`\alpha`$ of the record; they leave after the mark |
| 4 | attempt | picked | open, with $`c`$; step 3 is taken on it, but in the early form; its nonce has no mark of another attempt; its approval has not ended |
| | $`\psi`$, $`\psi'`$ | tested | 1,280 and 1,536 values; (T1) to (T3) on the integers as told, with $`\mathbf{w}_1`$ and $`c`$ of the record and $`\mathbf{t}_0`$ of the batch |
| | $`x'`$, $`\delta`$, the six values | formed | from these, $`M'`$, $`R'`$ and $`c`$ of the record and its seeds, with $`R^u`$ under the name of its nonce |
| close, timeout | attempt | free | it closes the attempt; a timeout may also drop the nonce, which then counts as spent |
| start from the store | all fields | as the base | Table A of [3H]; no record and no mark comes back |
| coordinator: all steps | rows, $`\mathbf{g}`$, tokens, list, replies | free | it holds no secret, and it outputs a triple only if Verify accepts |

**Table C.** The form ahead: the steps whose inputs differ from its base. A failed Test ends the attempt, and a refusal in key generation, or in a batch after its task, ends the run. Each other refusal changes nothing, but for the strike of a nonce in the base. *Fix* and *bits* are the two steps of round 2. One message may carry both, in this order, and each is taken or refused as a step of its own.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| key generation, start | committee | trusted; tested | Table A of [HG], with the form *ahead*; the run's name and $`\mathsf{kid}`$ hash it |
| store, load; a user | shape | as the base | it holds the form |
| each later step | program, values to send, steps of signing | formed | from the shape of the key; no task, request or reply names a form |
| batch, task | donors | picked | none; a helper keeps no mark on a nonce and no old point, and takes no vouch |
| batch, other steps | all fields | as the base | the circuit of section 1 of [HG] |
| sender | request, batch, groups | as the base | passed in this process; not spent, and marked before a byte leaves |
| | bare point | formed | one for each named group, from the points of $`\xi`$ and $`\mathbf{x}`$ that the batch gave out at degree $`D_0`$, with $`\mathbf{A}`$ from the record of its key; it leaves in the act that sends the values and MACs, and in no other |
| | values under streams | formed | $`\xi`$, $`E`$, $`\mathbf{m}`$ and the tags; each tag reads $`E`$, $`\xi`$ and $`\mathbf{x}`$ |
| give a nonce; take | all fields | as the base | it forms no share of $`\mathbf{x}`$, and is given no bare point |
| round 1 | attempt; $`M'`$ | as the base | taken and fresh; approved for this $`\mathsf{kid}`$ and $`S`$; this act opens the record |
| fix | attempt | picked | its record holds $`d_1`$ and no $`c^\ast`$ |
| | $`E^\ast`$ | tested | 308 values in $`[0, q)`$ |
| | $`\mathbf{w}_1`$, $`c^\ast`$, $`d_2`$, $`\tilde\psi_j`$ | formed | from $`E^\ast`$, the record, $`\mathsf{pub}`$ as taken and the record of the key; the mask is that of the base for $`[\psi]`$ |
| bits | attempt | picked | its record holds $`c^\ast`$; may come again until the attempt ends |
| | vector | picked | $`\tilde\psi_j`$ or $`2\mathbf{A}\tilde\psi_j`$, each read in $`[0, q)`$ |
| | positions | free | one mask of 23 bits for each coefficient of this vector, with any bits set |
| round 3 | attempt | picked | its record holds $`c^\ast`$; the act that sends erases the record |
| | $`\psi^\ast`$, $`\psi'^\ast`$ | tested | 1,280 and 1,536 values in $`[0, q)`$; Test, with $`\mathbf{w}_1`$ and $`c^\ast`$ of the record, $`o`$ from $`\mathsf{pub}`$ and $`\mathbf{t}_0`$ of the key; both enter $`d_3`$ and $`V^\ast`$ |
| close | attempt | picked | none; a signer gives no vouch |
| drop, restart | attempt, nonce, batch | as the base | a record ends with its attempt, and a restart holds none |
| coordinator | $`\mathsf{kid}`$, shape, $`\rho`$, $`\mathbf{t}`$, task; $`M'`$ | trusted | its own record; its caller |
| | bare points, bits, all other messages | free | it holds no key |
| | $`\mathbf{z}`$ and hints | tested | Verify on $`M'`$ under this public key |

In this form, each of the following puts one nonce under two challenges, which reveals the key: a group handed off twice, an attempt that takes a second message, and a batch or attempt that reappears after a restart.

## 4. Rules, and what breaks without them

Removing a rule of sections 2 and 3, singly or together with the rules that support it, can expose the key, open a mask on an attempt whose true values fail, let a false release pass or allow a signature to be forged. Three programs, [a toy for the late and early forms](../code/calc/variants/stored_value_toy.py), [a toy on 13 helpers with three slots](../code/calc/variants/stored_value_packed_toy.py) and [a script of attacks](../code/calc/variants/stored_value_attacks.py), run the attacks of Table 1 with full-size parameters. Each assumes an ideal adder or batch, and none models links, tokens, verdicts, labels or MACs.<sup>measured</sup> The last two rows use a key shared by the late and the early form.

| Rule or term that is dropped | What follows | With the rule kept |
|-|-|-|
| subkeys only with the nonce marked spent | two attempts on one nonce leak $`\psi`$ under two challenges, and with it the key | refused |
| a closed attempt answers nothing, and step 3 refuses another attempt's mark | if both are dropped, asking for the closed attempt's subkeys after a later attempt on the nonce gives the key | refused when either is kept |
| marks under the batch that made the nonce | a nonce named by a later batch takes step 3 twice, and the key follows | refused |
| locks only after step 3 on this attempt | the two locks known to a helper show 22 values of $`\psi`$ on a free nonce; 64 answers, each a release under an approval of its own, gave the key | refused |
| subkeys name the attempt | subkeys from another nonce open two attempts on a free nonce, and give the key | the pads do not fit |
| no reuse where $`\mathbf{V}`$ opens early or ahead | the key, though no share of $`\psi`$ itself was sent | refused in [the early form](../code/calc/variants/stored_value_attacks.py); in [the form ahead](../code/calc/variants/stored_value_packed_toy.py), no key on a new nonce (0 of 10, against 10 of 10) |
| the low digit inside $`\mathbf{V}`$ | the wrap of a refused coefficient is told from the four values of a run, in [251 of 251 cases, 8 of them wrapped](../code/calc/variants/stored_value_toy.py), and on packed helpers in [191 of 191, of which 8 wrapped](../code/calc/variants/stored_value_packed_toy.py) | no remainder with the digit inside |
| $`\psi'`$ and the seeds of $`\eta`$ inside the lock | with the low part alone outside the lock a false low part opens the masks, and with the seeds alone a false seed does; neither lie passes the other rule; on packed helpers a false low part opens them in [20 of 20 lies](../code/calc/variants/stored_value_packed_toy.py) if the lock does not read it | no mask opens |
| none: no step checks $`\mathbf{V}`$ | – | on packed helpers, a false bare point of $`\mathbf{V}`$ left the locks shut in [11 of 11 views that passed](../code/calc/variants/stored_value_packed_toy.py) |
| in the form ahead, $`c`$ fixed once, and bits read from the record | with either dropped, bits under two challenges on one nonce give [the key in 10 of 10](../code/calc/variants/stored_value_attacks.py) | no key (0 of 10) |
| the form in $`\mathsf{rid}`$ | $`D`$ answers one request in two forms, the early pad opens $`\mathbf{V}`$ on a free nonce beside a corrupt evaluator, and step 3 in a later batch gives the key | the pad does not fit |
| a signer reads the form from $`\mathsf{rid}`$ | step 1 run as late and step 2 as early give the key | refused |

**Table 1.** Attacks on the rules of sections 2 and 3. Most filled cells of the last column are refusals by the rule, and "no remainder" is Lemma 1 itself, so this column does not test secrecy. Known wraps are linear inequalities on the key, and [they add up](../ideas/test-opened/wrapped-response.md#leakage-from-rejected-attempts).

**Dropped rules of Tables A and B.** [Another toy](../code/calc/variants/stored_forms_inputs.py) applies the attacks below to section 3 with full-size parameters, in each case with rules of Tables A and B removed. It treats key generation, moves, the adder and its check, the KEM and the links as ideal.<sup>[measured](../code/calc/variants/stored_forms_inputs.py)</sup>

| Table | Rule dropped | What showed or passed |
|-|-|-|
| A | the form in $`\mathsf{rid}`$; early: both tests on the plan and the mark of step 1; labels name the attempt, for $`[\xi']`$ and for subkeys | the key |
| | no part at the signers, at helper and signer | a false release, 4 of 4 |
| | rows and verdicts wait; verdicts read the list | a release under a challenge from false high bits, 4 of 4 each |
| | the pool at evaluator and signer, against a nonce of one form that is named in another | nothing by itself (0 of 4; for the test of the pool as a whole see Table 1 of [3H]); the key, 4 of 4, if the closing in step 1 and the mark of the attempt (Table B) go too |
| | settings note the least $`T`$ | a reader took a key that was read |
| B | the form from the record (steps of the early form on another batch); $`c`$ once; $`c`$ from the record; $`\psi_j`$ after step 3; step 3 marks; marks under names | the key |
| | the test of the mark in step 3, and one of these: a free nonce in step 1, step 1 closes the others, an open attempt in step 2, an open attempt in step 3 | the key |
| | held as free, at open (Table A) and in steps 1 and 3, after a restart | the key |
| | step 4 after step 3; step 4 once and the end of the approval; (T1) and (T2); (T3); $`\psi'`$ under the lock | a false release |
| | range of $`R'`$, where $`q`$ is added to a coefficient under $`2^{23} - q`$, so the value fits 23 bits; $`R'`$ from the record; $`R'`$ under the lock | a release under a challenge from false high bits, 4 of 4 each |
| | an approval names the key; $`\mu`$ is formed | a forgery |
| | an approval names the fingerprints | a forgery, 4 of 4: an approval made for another registration of the signer signs under this one |
| | an approval ends | two signatures on one approval |
| | unused attempt | two signatures on a message that was approved once; an approval for another message ends in place of the first |

**Table 2.** Moves of a lying coordinator beside one helper and $`T - 1`$ signers, each with its rule dropped. Rules joined by *and* are dropped together. A *false release* opens the seeds of the hidden piece on an attempt whose true values fail. For five rules, in two rows, they open under a challenge hashed from false high bits, while the told values pass (T1) to (T3). The moves run at $`T`$ = 2 or 3.<sup>[measured](../code/calc/variants/stored_forms_inputs.py)</sup>

Step 3 on this attempt implies the mark at step 4. Dropping that mark together with the tests of a free nonce and of step 3 before step 4 gives a false release.

## 5. Limits

1. **Any two of the three helpers can recover the key.** They can do this right away or from a single signature. The helpers never see a message and are offline during signing. The limitations listed in section 5 of [3H] apply here. In the form ahead, [those of helped Gyre](../ideas/test-opened/gyre-helped.md#limits) apply: any $`h + 1`$ helpers learn the nonces of a batch, and through them the key. On three helpers, the bound $`T`$ and the list are rules that the helpers keep for a given key, and earlier values remain in force. Hence a party relying on the key takes, from fresh reports by the helpers, the smallest $`T`$ ever held and every name ever listed, and these reports do not cover later changes or earlier holders.
2. **Marks and records are one-time state held in memory.** A signer that has been copied sends $`\psi_j`$ under two challenges. Subkeys together with the rest of $`\psi'_j`$, and the locks a helper knows, offer other ways to send it. Run with subkeys and the low part on two copies, the attack recovered [the key in 10 of 10, and 0 of 10 with no copy](../code/calc/variants/stored_value_attacks.py).
3. **Saving bytes adds rounds.** In every attempt, each stage of top bits is one round trip, with all of $`S`$ online. False bits from a corrupt signer can waste attempts and nonces, and the signer goes unidentified.
4. As with the base designs, signatures are distinguishable from those of a single signer.
5. **The form ahead forgoes two properties of [HG]:** the reuse of nonces, and adaptive corruption, since a helper that is corrupted late would have to be explained beside its bare point. Its terms tally all slots that helpers hand off, whether used or not, and a hand-off needs no approval.

## 6. Credit

The stored value and the top bits that need no check are taken from [the dealt wrap](dealt-wrap.md), whose [credits](../ideas/test-opened/dealt-wrap.md#credits) apply to this file. The identity is the verification equation itself, and as [Azouaoui et al., 2022](../references.md#abc22) observe in section 3.2, it makes the low part public after a pass. In linear form it appears as a relation in [the link of leaders](nunatak-wider.md#a2-one-link-for-all-bits). Azouaoui et al. (section 3.3) also note that $`\mathbf{A}`$ inverts on an exact image, and [Niot, 2026](https://eprint.iacr.org/2026/1386) uses this to recover nonces, bounding the failure probability by $`2^{-38}`$. Halting at the first failing polynomial is the early evaluation of [Ravi et al., 2019](https://eprint.iacr.org/2019/420). The idea of sending top bits first appears in [Brassard, Devroye and Gravel](../references.md#bdg16), and [Nunatak](nunatak.md#12-the-protocol) sends 16 of them in a single stage. Expanding shares from seeds dates to [Gilboa and Ishai, 1999](../references.md#gi99), and [Katz, Kolesnikov and Wang, 2018](../references.md#kkw18) open a party's shares using its seed plus a single correction. Here the low digit lies inside the stored value, so all four values can safely be revealed together. In addition, the inversion saves a message, and one correction covers both the top bits and the opening.
