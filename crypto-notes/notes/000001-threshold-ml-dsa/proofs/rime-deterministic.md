# Deterministic Rime: signing with no state and no coins

This page specifies a deterministic form of Rime. Each signer derives its nonces from its key and the session, proves in zero knowledge that the vector it sends is the one its key derives, and checks the proofs of the other signers before replying. It is meant to be read after [the specification of Rime](../specs/rime.md) and sections 3 to 6 of [its proof](rime.md).

A Rime signer stores state between the vector it sends and the response it gives, because two responses on one nonce betray its share. A restored snapshot or a cloned process can put that state to use twice. In this form a signer stores nothing between steps, and a repeated request draws the same reply each time.

Theorem 1 proves that the bounds of Rime's main proof survive for the form, with three terms changed, when signing can be reset and cloned. In the model there are as many as $`T-1`$ corrupt parties and a classical adversary, and key generation involves no trusted dealer, runs on fresh bytes and is never cloned. The bound goes through for Theorems 2 and 3 of the main proof. Theorem 3 deals with a corrupt set not fixed from the start, by guessing the set and calling on the static bound as a black box. The proof ends at the same place as the main proof, with MLWE, SelfTargetMSIS and the other problems in Table 2 of that proof, and adds four premises:

- zero knowledge of the proof system;
- true-simulation extractability of the proof system;
- that a collision of KMACXOF256 on the key identifier is hard to find (two keys that agree in the first 64 bytes of $`F`$ under purpose ID);
- for the model, that $`F`$ is a fixed function whose code is part of the proof system's two relations, and that SHAKE256, SHAKE128 and the proof system's oracle $`G`$ are independent of it.

As long as $`F`$ and SHAKE share Keccak-f, the last premise puts the machinery on rung 4b, the rung at which no reduction to a studied problem is known. Proposition 2 identifies what the key depends on. If $`T-1`$ parties are corrupt, one accepted proof for a false vector that moves the picks puts the key in the adversary's hands, so the secrecy of the key hinges on the soundness of every proof a signer accepts in signing. Such a proof spans thousands of Keccak calls. Section 5 turns to the cost of the form and its limits.

## 1. The form

The base is Rime in two rounds after the message, on a row of Table 1 of the specification with its first column $`K`$. The form has its own byte in the group description and its own prefix of H. A second byte gives it the Gaussian pieces and the rows of [parameter set 5](../specs/rime-variants.md#3-gaussian-pieces). Offer and Commit go, and a signer keeps nothing between steps. The coordinator relays vectors and proofs, and combines as in the base. The salt of a request comes from a set of $`n_{\rm salt}`$ strings that the description fixes.

Let $`(\mathsf{P}, \mathsf{V})`$ be a non-interactive proof system with a random oracle $`G`$ of its own. The prover draws no coins beyond a seed of 64 bytes, $`\mathsf{V}`$ draws none and accepts what $`\mathsf{P}`$ gives on a true statement, and proofs have one length for each relation. Write $`\mathit{id}_l`$ for KeyId(kappa_l, l, l) as public lists it, and $`\lambda = H(\mathsf{id}, \mathit{sid})`$ for its label. A statement is encoded injectively, with its fields framed as the parts of H. Labels stand in it as strings, so neither relation calls an oracle.

- A *key statement* is $`(\mathsf{key}, l, \lambda, \mathit{id}_l)`$. It holds for $`\kappa`$ if the first 64 bytes of $`F(\kappa, \mathrm{ID}, \mathrm{pair}(l, l), \lambda)`$ are $`\mathit{id}_l`$.
- A *nonce statement* is $`(\mathsf{nonce}, \mathit{gid}, l, \mathit{ssid}, \lambda, \mathit{id}_l, \mathbf{A}, V, \lambda_0, \dots, \lambda_{K-1}, \mathit{hi})`$. It holds for $`\kappa`$ if the key statement does, no draw Sample($`\kappa`$, NONCE, $`\lambda_j`$, $`32V`$, $`V`$) fails, and $`\mathit{hi}_j`$ is Cell of the image of draw $`j`$. So one key admits one vector hi at most.

```text
Prove(st) = P(st, kappa_i, seed = H("proof/seed", [root, st]));   Load also returns root

Key generation:  the entry of round 3 ends with Prove(own key statement)
                 at reply 3:  (D0) V accepts the proof of each other party on its key statement

Reveal(S, salt, ctx, msg):
1  (V12), (V14), and salt lies in the set;   mu as in step 9;   ssid = H("session", [gid, mu, S, salt])
2  for l in S:  tk_l = H("token", [gid, l, ssid]);   lambda_(l,j) = H("nonce", [tk_l, j]) for j < K
3  for j < K:  ybar_j = Sample(kappa_i, NONCE, lambda_(i,j), 32 V, V), abort if a draw fails;   hi_j = Cell(image of ybar_j)
4  send pack(hi, 10) and Prove(own nonce statement)

Sign(S, salt, ctx, msg, hi_l and a proof for l in S):
5  steps 1 to 3;   (D1) the vector at the own place is hi
6  (D2) for each other l, V accepts the proof on the nonce statement that the signer forms from its own public data, ssid and hi_l
7  steps 12 to 17 of the base, with tk_i for tk, the sum of the hi_l mod 1024 for the kept sum, and no pads
```

## 2. Model and premises

The game is that of [Definition 1](rime.md#3-the-model), in which the adversary sends any Reveal or Sign request to any process that passed Recover, as many times as it chooses. Because a reply is determined by seed, recovery data and request, the game covers any reset, clone, restored disk or source of randomness in signing. Key generation and acknowledgements run as the definition specifies, on fresh bytes, and are never cloned. All honest processes compute the functions this file prints.

A party *binds* ssid the first time it sends hi, and it *answers* when it first replies to Sign. *Complete*, *released* and the three wins take their meaning from the base. The host approves all requests, and the weak win is decided by bindings and nothing else. $`Q_s`$ counts the distinct ssid values under a key on which an honest party gets past step 1, with $`Q_a = Q_sK`$. Table 2 of the main proof gains three premises.

| Name | Problem |
|-|-|
| ZK | A simulator $`\mathsf{Sim}`$ gets statements alone and may program $`G`$. Tell $`\mathsf{P}`$ on fresh uniform seeds from $`\mathsf{Sim}`$, with calls to $`G`$ and calls on true statements with their witnesses. |
| SE | An extractor $`\mathsf{Ext}`$ reads the log of $`G`$. Call $`G`$, and $`\mathsf{Sim}`$ on true statements with their witnesses, and hand in pairs of a statement and a proof at any time. Win if $`\mathsf{V}`$ accepts a pair whose statement $`\mathsf{Sim}`$ never got, and $`\mathsf{Ext}`$ on the log up to then gives no witness. This is true-simulation extractability ([Dodis, Haralambiev, López-Alt and Wichs, 2010](https://doi.org/10.1007/978-3-642-17373-8_35), Definition 5), with the log in place of the extraction key and many pairs in place of one. |
| BIND | Find $`\kappa \ne \kappa'`$, a counter and a label on which $`F`$ with the purpose ID gives the same first 64 bytes. This is a collision of KMACXOF256. |

Their advantages are read at the proofs that honest parties make and check under all keys, and at the queries to $`G`$ by anyone, which $`Q_h`$ does not count. Their solvers may query all three oracles. A request for Sign can come again with other proofs, so $`Q_h`$ caps the checks and $`Q_s`$ does not. If each query to $`G`$ gives with chance $`2^{-s}`$ a proof that $`\mathsf{V}`$ accepts and $`\mathsf{Ext}`$ cannot open, then at $`2^{128}`$ queries $`\mathsf{Adv}_{\rm SE}`$ stays under the $`2^{-101}`$ of the main proof's other terms only from $`s = 229`$ on. A generic search gives $`\mathsf{Adv}_{\rm BIND}`$ about $`2^{-257}`$ at $`2^{128}`$ calls of $`F`$.<sup>[computed](../code/calc/terms/rime.py)</sup>

The fourth premise concerns the model: $`F`$ is a fixed function, whose code is part of both relations, and SHAKE256, SHAKE128 and $`G`$ are independent of it. In the specification, $`F`$ and SHAKE both use Keccak-f, and [no one ideal permutation captures both readings](aggregate-flat-forms.md#2-the-proofs-hash-beside-shake). This leaves the premise a heuristic, with the machinery placed on [rung 4b](../ideas/ground/assumptions.md). The proof calls on PRF, BIND and the premises on the two relations, and on no other property of $`F`$. With that, whenever $`F`$ shares no primitive with SHAKE or $`G`$, the premise is simply the random oracle model.

## 3. Unforgeability

**Theorem 1.** In this game, under these four premises, [Theorem 1 of the main proof](rime.md#4-the-theorems) holds with three changes. The term $`\varepsilon_{\rm once}`$ loses $`Q_{\rm off}^22^{-385}`$ and gains $`\mathsf{Adv}_{\rm ZK} + \mathsf{Adv}_{\rm SE} + \mathsf{Adv}_{\rm BIND}`$, the term $`\varepsilon_1`$ is 0, and $`\varepsilon_2`$ gains $`TQ_he_{\rm s}2^{-15000}`$. With these terms Corollary 1, Theorems 2 and 3 and the option of fewer attempts hold too. All of this holds under the second byte, with $`p_{\rm pass}`$ and the figures that go with [Theorem V2](rime-variants.md#3-gaussian-pieces). Each reduction also runs $`\mathsf{Sim}`$ and $`\mathsf{Ext}`$, and draws the nonces of the corrupt signers.<sup>proof</sup>

At $`2^{64}`$ values ssid the factors on MLWE and SelfTargetMSIS are therefore unchanged from [the base](rime.md#4-the-theorems): 1.51 and 1.51 for the weak win on stock pieces.

*Proof.* We follow the games of [Table 3](rime.md#5-the-games) and [Appendix A](rime.md#appendix-a-proof-of-lemma-1).

*Games 1 and 2.* There are no offers and no digests cm. By B1 a value ssid fixes gid, $`\mu`$, $`S`$ and the salt, a token fixes party and ssid, and labels of distinct inputs differ. The hash for seeds joins the hashes on the hidden value root. It has a prefix of its own, so the count of B5 stands, and root reaches the adversary only through outputs of hashes. Step 2 of the appendix holds unchanged. So under each gid that Check accepts on the group, all processes of an honest party hold one secret, and a run of each honest party passed (D0) on the identifiers that public lists.

*Game 2a simulates proofs.* Keep a table by root and statement, and fill it from $`\mathsf{Sim}`$. Each statement is true and names its maker's place. Its seed is an output on root that nobody else queries (B5), so it is uniform and read by $`\mathsf{P}`$ alone, and a repeated call gets the stored proof in both games. This costs $`\mathsf{Adv}_{\rm ZK}`$.

*Game 2b fixes one vector for each place.* When an honest run first accepts a proof on a key statement of a corrupt place $`l`$, run $`\mathsf{Ext}`$, and abort if it gives no witness (E1). Under gid let $`\kappa^\ast_l`$ be this witness for the statement that public fixes. The *reference* of $`(l, \mathit{ssid})`$ is the vector hi that step 3 gives under $`\kappa_l`$ for an honest $`l`$ and under $`\kappa^\ast_l`$ for a corrupt one, or none if a draw fails. Abort if (D2) passes at an honest party on a vector that is not the reference (E2).

The solver for SE runs Game 2a, where all keys are real, so it holds a witness for each call to $`\mathsf{Sim}`$. It hands in each accepted pair at a corrupt place, and each pair that (D2) accepts at an honest place on a vector off the reference. $`\mathsf{Sim}`$ gets no statement of a corrupt place, and among the nonce statements of an honest $`l`$ on ssid only the one with the reference, so it never gets these. Unless this solver wins, E1 does not occur, and at E2 the extractor gives a key $`\kappa'`$ with the identifier $`\mathit{id}_l`$ and another vector than the reference key gives. Then the two keys differ, and both give $`\mathit{id}_l`$ on $`\lambda`$, by (V8) or by E1. A solver for BIND that runs $`G`$, $`\mathsf{Sim}`$ and $`\mathsf{Ext}`$ itself outputs them. This costs $`\mathsf{Adv}_{\rm SE} + \mathsf{Adv}_{\rm BIND}`$. Later games keep both aborts and run $`\mathsf{Ext}`$ on key statements alone.

*Games 3 and 4.* An honest $`\kappa_i`$ now enters only $`F`$, and E2 reads it only through calls of $`F`$, so step 5 replaces it as in the base. Lemmas 1 and 3 hold, and the game knows each $`\kappa^\ast_l`$ before the first Recover on gid.

*Single use*, in place of Lemma 2. By (D1) and E2 a Sign that passes on ssid reads the reference at each place. So sums, picks and lb are functions of ssid. A nonce has the label of one $`(i, \mathit{ssid}, j)`$, and its coins and masks have labels on $`\mathit{tk}_i`$, lb and $`j`$. So all replies of $`i`$ to Reveal on ssid are equal, and so are all replies of a Sign that passes. A nonce meets one challenge and one flag, a mask label serves one response of a party, and we count the first reply alone.

*Games 5 and 6.* Keep one entry for each honest $`i`$ and ssid, drawn at its first use: a bit that says whether a draw fails, and nonces given no failure. This is exact. An entry is read only on a value ssid that $`Q_s`$ counts, so at most $`Q_aT`$ nonces and $`Q_a\binom{T}{2}`$ masks are drawn, on distinct labels, and Lemma 4 gives $`\Lambda_{\rm s}`$.

*Game 7* first lets (D1) fail at an own place that has not bound ssid, and aborts if (D2) passes at an honest place that has not. Any vector but the reference already failed (D1) or met E2. So a run changes only if a request for Sign passes step 1 and lists the reference of an honest place before its binding. In the new game no reply reads the nonces of an unbound entry, so we draw them at the binding. By Lemma 3(a) the image of nonce 0 has masses at most $`e_{\rm s}q^{-1536}`$, and a cell holds at most 8,185 values. So a vector that was listed earlier is the reference with chance at most $`e_{\rm s}(8185/q)^{1536} \lt e_{\rm s}2^{-15000}`$. Each such request makes a query in step 1 and lists $`T`$ vectors.

From here a Sign passes only on a complete session, and its tests at honest places compare sent bytes. Call a complete session *extractable* if each corrupt place has a reference. On others no Sign passes, by E2. This is all that the proof of Lemma 5 takes from (V13) and (V15). Simulated proofs read hi and public values alone, so the draws split into image, flag and release as in the base.

*Game 8.* At the completion draw the tokens and labels of the corrupt places, if they are unread, and form the references from $`\kappa^\ast_l`$. They do not read the entry of $`l_\ast`$, and the other honest vectors were sent before. So the sum is the hi of $`l_\ast`$ plus a fixed vector, mod 1,024, which is the premise in the proof of Lemma 6.

*Games 9 to 12 and the end.* Each $`(i, \mathit{ssid}, j)`$ has one image, one flag and one release at most, so Lemma 10 gives the same $`\Lambda`$. In Game 11 the kept trial gives the vector of $`l_\ast`$, which $`\mathsf{Sim}`$ then proves. The new aborts are tests on the log, the tables and the keys $`\kappa^\ast_l`$, which read $`\mathbf{s}_\ast`$ only through $`\mathbf{t}_\ast`$. No new input of SHAKE is programmed. So Lemmas 11 and 12 hold unchanged, and a programmed input lies on a complete session, which an honest party bound.

Corollary 1 starts in Game 12, and the second byte changes pieces and rows alone. Theorem 2 adds a solver that holds all secrets. Theorem 3 uses the static bound as a black box, and its adversaries run $`\mathsf{P}`$ for the guessed set through $`G`$. The proof reads $`K`$ through $`Q_a`$ alone. ∎

## 4. A false proof that moves the picks gives the key

**Proposition 2.** Let $`S`$ hold one honest party $`i`$ and $`T - 1`$ corrupt ones that ran key generation by the text. (a) Let $`i`$ answer ssid on two lists of vectors. If an attempt has picks with $`c \ne c'`$ and both flags are set, the two responses give the key. For (b) and (c) take the first byte, and let $`\mathbf{A}`$ be good, the table balanced, the proofs of $`i`$ simulated, $`F`$ under $`\kappa_i`$ random and draws exact, as in Game 6 with no abort at E2. (b) Outside B1, let both lists and their proofs read the nonces of $`i`$ through hi alone. Then an attempt with picks $`c \ne c'`$ gets both flags with chance above $`0.98M^{-2}`$. (c) Let one list be true. Let the other add 128 to the first entry of each $`\mathit{hi}_j`$ of one corrupt party, mod 1,024, with a proof that $`\mathsf{V}`$ accepted before a request on ssid reached $`i`$. At the row's $`K`$, the chance that no attempt meets (a) is at most $`(1 - 0.957M^{-2})^K \lt 0.004`$, plus the chances of B1, of an old input and of a failed draw.<sup>proof</sup>

*Proof.* (a) The corrupt parties hold all pair keys of $`i`$ in $`S`$ and remove the masks. Times $`L`$, the responses are $`L\mathbf{y} + c\,\hat{\mathbf{s}}_1`$ and $`L\mathbf{y} + c'\hat{\mathbf{s}}_1`$ mod $`q`$, with $`\lVert\hat{\mathbf{s}}_1\rVert_\infty \le 512`$ by the key check. [Theorem 8(b) on one nonce](lower-bounds/copies.md#3-one-nonce-two-challenges) gives $`\hat{\mathbf{s}}_1`$. The shares of $`S`$ sum to $`\mathbf{s}_1`$, and $`\mathbf{s}_2 = \mathbf{t} - \mathbf{A}\mathbf{s}_1`$.

(b) Fix all images and oracle values, and with them both shifts $`\mathbf{v}`$ and $`\mathbf{v}'`$, of length at most $`\nu_{\max}`$ by Lemma 9(a). Outside B1 the two values lb differ, so the coins are independent. For $`a = e^\theta`$ and $`b = e^{\theta'}`$ we have $`\min(1, a)\min(1, b) \ge ab - a^{20}b - ab^{20}`$. Completing the square and Lemma 3(a) give, within $`e_{\rm s}`$ on the coset, $`\mathbb{E}\,a^nb = M^{-n-1}\exp(\binom{n}{2}\nu^2 + n\langle\mathbf{v}, \mathbf{v}'\rangle_\Sigma)`$. So both flags are set with chance at least $`M^{-2}(e^{-\nu_{\max}^2}/e_{\rm s} - 2e_{\rm s}e^{210\nu_{\max}^2}M^{-19}) - 2d_0 \gt 0.98M^{-2}`$, as all rows have $`\nu_{\max} \lt 0.113`$ and $`M \gt 1.594`$.<sup>[computed](../code/calc/rime/constants.py)</sup>

(c) An opened value $`x`$ has the phase $`32(2x + T)`$ (proof of Lemma 6), so 128 cells move one phase by two intervals of 4,096. The offset, the near places and the signs of the moves read phases mod 4,096, so they stay. At the moved place $`\mathbf{w}_1`$ is $`u`$ or $`u \pm 1`$ on one list and $`u + 2`$ or $`u + 2 \pm 1`$ on the other, mod 16 and with one sign, so the sixteen inputs of an attempt differ. The images of $`i`$ are drawn after the false vector and its proof, so an input is old with chance at most $`2Ke_{\rm s}(Q_h + 16K)2^{-6000}`$ by Lemma 6. On new inputs both lists have a pick, with $`c \ne c'`$, with chance at least $`(p_0 - 2^{-71})^2 - 64 \cdot 2^{-225} \gt 0.977`$ by Lemma 9(d). On new inputs the attempts are independent, so (b) gives the bound with $`0.98 \cdot 0.977 \gt 0.957`$. In [Table 1 of the specification](../specs/rime.md#3-parameters) 2 of 2 is the worst row, at 0.0035 for $`M = 1.594`$ and $`K = 12`$. ∎

The probability that an honest signer accepts such a proof thus enters key secrecy as a term with weight above 0.996, up to $`\mathsf{Adv}_{\rm ZK}`$, $`\mathsf{Adv}_{\rm PRF}`$, $`\varepsilon_A`$ and the distance of $`K`$ draws from exact ones. The table pairs each rule of the form with what happens when it is left out.

| Rule | Without it |
|-|-|
| (D2) before any flag or response | the attack above, with no proof, as for [hashed nonces under replays](stateless-rules.md#12-the-theorem) |
| (D1) | the same, with the false vector at the honest signer's own place |
| (D2) on a statement that the signer forms | parts (a) and (b), on a vector with a true proof for other labels, another identifier or another matrix |
| the token reads $`\mu`$ | one nonce answers two approved messages, as in parts (a) and (b) |
| the token reads $`S`$ | For $`N \gt T`$ let $`C`$ hold $`T - 1`$ corrupt parties, and so all pieces but $`\mathbf{s}_\ast`$. For honest $`i`$ and $`l`$ ask $`C \cup \lbrace i\rbrace`$, $`C \cup \lbrace l\rbrace`$ and the set of $`i`$, $`l`$ and $`T - 2`$ parties of $`C`$. At an attempt that all four honest replies flag, the two responses of the third session less the other two are $`(c_3 - c_1 - c_2)\mathbf{s}_{\ast,1}`$ plus known terms. The factor has an odd sum of coefficients, so it is not 0, and on stock pieces the product is at most $`147 \cdot 4`$ in size, so it lifts and divides as in Theorem 8. |
| the token reads the salt | Two salts of the set give independent coins on one nonce and one challenge. Where both flags are set, the nonce has the weight $`\varphi_\Sigma(\bar{\mathbf{y}} + \mathbf{v})^2/\varphi_\Sigma(\bar{\mathbf{y}}) = e^{\nu^2}\varphi_\Sigma(\bar{\mathbf{y}} + 2\mathbf{v})`$ up to clipping, so the response is centred at $`-\mathbf{v}`$ ([Proposition 2(b) on two tests](local-levers.md#2-two-tests-on-one-nonce), at $`c' = c`$). Beside $`T - 1`$ corrupt signers, $`2^{26.7}`$ to $`2^{27.8}`$ such responses give the share by least squares, as in the first row of Table 1 there.<sup>[computed](../code/calc/obstacles/local_levers.py)</sup> |
| the seed of a proof reads the statement | Let $`\mathsf{P}`$ expand the seed alone into the seeds of the virtual parties of a proof by MPC in the head. All proofs of $`i`$ then share these seeds and the witness $`\kappa_i`$, and each opens all parties but one, at a place that $`G`$ picks. Two proofs that hide different parties show $`\kappa_i`$, so each nonce and, from one unmasked response, the share. For a $`\mathsf{P}`$ that hashes the statement into its own coins we know no attack. |
| (D0) | Game 8 cannot form the corrupt vectors when the last honest one leaves, though the adversary can. We know no attack. |

## 5. Cost and limits

The form does its job on its four premises, and it is costly. A nonce statement involves 320 Keccak calls and 2,816 table look-ups for each nonce, making 4,482 calls at 2 of 3 and 24,002 at 3 of 5 on stock pieces (the key distribution of unmodified FIPS 204).<sup>[computed](../code/calc/security/randomness-stateless-counts.py)</sup> At 5 of 5, with $`K = 244`$, the count of calls is 78,082. These counts leave out the image: for each nonce the statement also holds 30 products in $`R_q`$ by the entries of $`\mathbf{A}`$, which the number-theoretic transform does in about 19,000 products modulo $`q`$ by public values, and 1,536 cells.<sup>[computed](../code/calc/terms/rime.py)</sup> During a session a signer proves one such statement and checks $`T - 1`$, and when $`T - 1`$ parties are corrupt the key stands or falls with the soundness of each proof it accepts (section 4).

The limits, in order of severity:

- Nothing stops a request from being repeated, so [one fault can leak the key](../security/randomness-stateless.md#fault-attacks).
- Two implementations that differ in a draw, a pick or a verdict of $`\mathsf{V}`$ on some ssid can have the effect of a false proof. A new form separates them but demands a new key, since the prefix of H enters $`\kappa_i`$ and the pieces. Under one key, implementations that take disjoint salts from the set never share a nonce, as a token fixes its salt.
- The adversary is classical. Key generation has no protection: cloned runs [can certify a key of the corrupt parties](rime.md#8-what-the-theorems-do-not-cover). [Theorem C on cloned runs](resets-rime.md#4-cloned-runs-with-no-locks) points to the one sound run that rules this out, but only for the base.
- A stateless signer does no counting. An approved message admits $`\binom{N}{T}n_{\rm salt}`$ values ssid, so it falls to the hosts to hold $`Q_s`$ to its bound through approvals and a small $`n_{\rm salt}`$. A failed session fails again on every repeat, and [one in 256 or so fails](rime.md#8-what-the-theorems-do-not-cover), so at $`N = T`$ a message goes unsigned with probability about $`256^{-n_{\rm salt}}`$.

The form takes after [MuSig-DN](../references.md#musig-dn), in which signers also derive their nonces and prove them in zero knowledge. Its section 1.1 notes that a commitment to the nonce key that binds only computationally calls for a proof of knowledge, and expects extraction by rewinding to blow up in concurrent sessions. MuSig-DN avoids extraction through a PRF under DDH. This form takes the other way, with BIND on $`\mathit{id}_l`$ and an extractor that reads the log. [Garillot et al.](../references.md#gkmn21) give the threshold form for Schnorr with a dishonest majority, a nonce key committed once in key generation and standard block ciphers. The extraction premise is adapted from the true-simulation extractability of [Dodis, Haralambiev, López-Alt and Wichs, 2010](https://doi.org/10.1007/978-3-642-17373-8_35).
