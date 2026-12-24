# Dealt Pingo as specified

This file proves that [Theorem 4 on dealt masks](glaze-helpers-whole.md#4-the-theorems) holds at its bound for the form printed in [the specification](../specs/glaze-helped-dealt.md) when the adversary receives the values that timing reveals. The bound then passes to texts in Lean that are read with random oracles. Under named premises, one of which concerns four parts that lack a refinement proof, [the code](../code/glaze/helped/src/dealt/README.md) gives the replies of these texts at cSHAKE256 and SHAKE. The bound itself stays in the model of random oracles.

The proof relies on four other files: sections 3 and 4 of [the file on helpers](pingo-wider-check.md#3-the-dealt-check) (cited as "online"), [the engine on dealt values](seed-engine-dealt.md) ("the dealt file"), [Pingo's code forms](pingo-code-forms.md) ("forms") and [the same step on seeds](pingo-helpers-as-specified.md) ("seeds"). Letters, games and lemmas W2 to W9 follow online. S 5 refers to section 5 of the specification.

The specification departs from the protocol of the proof on three points:

- It settles choices that the proof delegates to a public rule: who subtracts a listed value, where a value lies in a stream, and which weight a row takes. Each such choice is an instance of the rules.
- It writes out sums in two claims and in the engine's batch. The expanded sums are identities.
- It lets timing reveal some values. Any value revealed in this way is one the adversary can compute or a game can draw.

One step incurs a cost that has no counterpart on seeds. The code computes the matrix of the relation with two integer programs. On a random oracle, the probability that they differ anywhere is below $`2^{-1112}`$.

## 1. The theorem

**The form** is that of S 2 to S 9, on a parameter set of Table 1 there, with $`a`$ from 1 to 6 and $`T_0`$ from 13 to 25. Callers keep the duties of S 11, with (F1) for its duty on builds. So long-term seeds and the bytes of a run of key generation are [as in seeds](pingo-helpers-as-specified.md#1-the-theorem), and all other fresh bytes are uniform and unseen, but for 16 of the 64 bytes of Name, which are fixed before the other 48. An approval carries the names that (C14) tests. The game has one description and so one did, and the proof reads only the tests on kid, set and party. A *build* runs the form if it meets three rules, and signers may run different builds.
- (F1) *Values.* It computes the values that S 4 to S 9 print, with or without the test on did. Twist may take proposals from doubles, under [the premise on doubles](pingo-code-forms.md#5-twist-and-matrix-in-doubles), Matrix may be either program of Lemma 5, and SampleInBall, ExpandA and ML-DSA-87 may stop where seeds lets them.
- (F2) *Private draws.* It reads them by [layouts](pingo-code-forms.md#1-layouts), rules (L1), (L2) and (L4). The steps are 3, 5 and 7, and also step 8 and the link, whose printed program is Rows and whose inputs include the answers of $`\mathsf{H}`$ under the label of the rows. The value $`s_i`$ and the 32 bytes behind a note are strings, each the first 32 bytes of its stream.
- (F3) *Time.* Time and memory addresses show a function of the request, the reply, spare words and the trace of Table 1.

**The game** is that of Theorem 4, with its counts, where $`Q_h`$ counts the calls that the builds make. After each step of an honest party the adversary also gets the trace. It makes the choices that are left to a caller, and it may end a step early. Such a step counts as run to its end, as in seeds. A refusal of key generation in ML-DSA-87 ends the game, as there.

**Table 1.** The trace in signing. Key generation, Load and the derivation of a key show what [Table 1 of seeds](pingo-helpers-as-specified.md#1-the-theorem) lists.

| Row | What a trace holds | Source in `src/dealt` |
|-|-|-|
| 1 | each value that the step sends; in Prove, once (C8) has passed, $`\chi`$ | all steps |
| 2 | the digests of leaves; the listing of an own deal with its tree, from the step that forms it | `session.rs`, `deal.rs` |
| 3 | each test and program that reads only requests, approvals, values of rows 1 and 2, the description, public keys and calls on these, with the place where it stops: lengths and encodings, (C1), (C2), (C6) to (C8), (C12), (C14), (A2) to (A4), (T1), (D1), (D2), (D4) to (D8), (M4), (M5), (M8), (M9), Twist, Matrix, Steer, SampleInBall, weights and coins | all steps |
| 4 | one verdict for each of (M1), (M2), (M3), (M6) and (M7) | `engine.rs` |
| 5 | (C9), and the room of the pad in Score | `relation.rs` |
| 6 | the tallies of Fix, again at Commit, and of Latent, Nonce and Score, which are rows 8 and 9 of [Table 1 on counts](pingo-counts.md#1-the-model-and-the-theorems) | `attempt.rs`, `../nonce.rs` |
| 7 | the places of words at or above $`p`$ in the streams of deals, keys and pads | `fp.rs` |
| 8 | in Rows the tallies of both loops, with (D3), and for each dropped draw the places of refused bytes and of the first row that fails | `relation/rows.rs` |

**Theorem 1.** Let all honest parties run builds of the form. Then, for $`2 \le \alpha' \le 2^{28}`$,

```math
\Pr[\text{win}] \le \varepsilon_{\rm once} + R\Big(\varepsilon_{\rm run} + \varepsilon'_{\rm coin} + \varepsilon'_{\rm chk} + e^{\Lambda_{\rm s}}\varepsilon_{\rm core}^{\,1 - 2^{-14}}\Big),
```

with the terms of Theorem 4: $`\varepsilon'_{\rm coin} = Q_h2^{-251} + 3Q_h^22^{-512}`$ and $`\varepsilon'_{\rm chk} = 2^{-219} + Q_h2^{-222.8} + Q_sT'(2^{-159} + 2^{-170}) + Q_pT'2^{-170} + Q_pf2^{-160} + Q_af2^{-169.9}`$. The terms $`\varepsilon_{\rm once}`$, $`\varepsilon_{\rm run}`$, $`\varepsilon_{\rm core}`$ and $`\Lambda_{\rm s}`$ are the ones from [the base's theorem](pingo.md#6-the-theorem), evaluated at $`T' = 25`$ and $`f = 12`$, with the margin $`\mu_0`$ of Lemma W4 in $`Z`$ and with [Lemma 1 on keys](glaze-helpers-whole.md#2-the-lemma-on-keys) doing the work of Lemma K. The [values from one seed](pingo-keys.md#3-the-model-and-the-lemma) raise $`\varepsilon^{\rm K}_{\rm once}`$ by $`N(R_0 + 1)Q_h2^{-512} + N^2(R_0 + 1)^22^{-512}`$, where no honest holder runs key generation more than $`R_0`$ times. The terms for Name, the bounded samplers and Matrix are absorbed into $`Q_h2^{-222.8}`$ (section 5). $`\mathsf{Adv}_{\rm EUF}`$ is stated for a signer of ML-DSA-87 that [shows its rejected tries](signer-tries.md#2-the-theorem). K5 reads the specified key check. The overhead of a solver is a constant multiple of the work of the honest steps.<sup>[proof](#5-proof-of-theorem-1); constants [computed](../code/calc/variants/dealt_as_specified.py)</sup>

Hence the specified form keeps the loss of 0.35 and 0.39 bit on the core, and a signature requires $`T_0 - f`$ honest approvals. With at most $`2^{64}`$ runs per holder, the one-time terms linear in $`Q_h`$ stay below $`Q_h2^{-249.7}`$, as on seeds, which leaves $`RQ_h2^{-222.8}`$ as the leading term in calls. The factor $`R`$ also multiplies the core, beside these losses, and the terms that read no call, which are under $`2^{-90.1}`$ for one key at the caps. At $`R = R_0 = 2^{64}`$ the core loses 64 bits more, the terms that read no call come to $`2^{-26.1}`$, and the leading term is $`Q_h2^{-158.8}`$, so the bound is void from $`2^{158.8}`$ calls.<sup>[computed](../code/calc/terms/own_keys.py)</sup> [The quantum theorem](pingo-dealt-quantum.md#1-the-theorem) pays the random sums behind this term once, for all keys. The code is the subject of section 6.

*Remark (sources).* Theorem 1 holds with its terms intact if the fresh bytes of signing are altered in two ways. Long-term seeds and the bytes of a run of key generation are as described above. (i) The adversary controls the bytes of all steps but Name. (ii) The 64 bytes of Name split into a number, which differs between any two calls on stores of one source, and 48 bytes that are uniform when first drawn and stay unseen, but may recur at later calls on this source.<sup>proof</sup>

*Proof.* (i) Each such string is read only as the last part of an input under draw, whose other parts are the own seed, pid, the party, a byte and, in a block, $`b`$. By (P1) an honest party runs each step once on a pid and block, and each byte serves one step. So it forms each such input once, whatever the string. At Roots one string serves all blocks, under distinct $`b`$. Game 2 stops at a foreign call that holds the own seed, which K3 hides. So these streams are uniform and read by their step alone, which is (P3), and the stop at the string itself is not used, as in [Game 2 of the base](pingo.md#games-1-to-3-one-key-ideal-streams-and-coins). The value $`s_i`$, the seed of a block and the bytes behind a note are outputs of such streams. In the code later calls of Coins may form the input under the byte 11 again, and they drop its output unread.

(ii) Game 1 asks only that the call of an honest Name under fresh is new. An earlier Name on the same source has another number. Each other call, a Name on another source too, must hold one of at most $`Q_n`$ strings of 48 bytes that are uniform to it, and time shows no bit of them by (F3). This costs $`Q_nQ_h2^{-384} \le Q_h2^{-320}`$, as in Lemma 1 (c) of seeds. Later games read only the 32 bytes that are sent. $`\square`$

## 2. Deals

**Lemma 1 (deals).** (a) $`\mathbb{F}_p`$, $`\mathbb{K}`$, $`\mathbb{B}`$ and $`\mathbb{L}`$ of S 2 are fields. (b) Each deal of S 5 is a deal of [section 3.1 of online](pingo-wider-check.md#31-deals) at degree 12, and Lemma W3 holds for it. (c) Let the streams of honest groups be uniform. Then the places of words at or above $`p`$ are independent of all values that are kept, and Lemma W3 (c) holds given these places, at whatever time a listing shows.<sup>proof; (a) and the counts of runs [computed](../code/calc/variants/dealt_as_specified.py); that $`p`$ is prime in [Lean](../lean/ties/Refine/PingoHelped/Statement/DealtFields.lean)</sup>

*Proof.* (a) We have $`p \equiv 1 \pmod 3`$ and $`3^{(p-1)/3} \ne 1`$, so the cubic $`X^3 - 3`$ has no root. Both binary moduli are irreducible over $`\mathrm{GF}(2)`$. A root of the second has degree 51, which is prime to 5, so it keeps this degree over $`\mathbb{B}`$.

(b) Take [the wedge dealing](wedge-dealing.md#1-the-dealing) with $`m = 24`$ receivers and $`e = 12`$, so $`s = 11`$. In both fields $`12 = f = d = T - 1 - d`$. A vector on the receivers lies on a polynomial of degree 12 exactly if each entry at a member $`u_i`$ of $`U`$ is $`\sum_r\ell_r(u_i)x_r`$ over the 13 others. This says $`\sum_px_p\mathbf{h}_p = 0`$ for the columns of S 5, so they form the parity-check matrix that is the identity on $`U`$, and the lines for draft, listed value and point are steps 1 to 3 there. The 13 receivers outside $`U`$ keep their drafts, which fix the polynomial by Lemma 1 there, and so $`r(0)`$ and $`r(i)`$.

The sizes of the runs decrease from $`a \le 6 \lt s + 1`$, and by induction on $`a`$ their sharings reach the count. A group of $`a' + 1`$ members serves runs of size $`a'`$ only, so its $`n`$-th value serves one run. In $`\mathbb{B}`$ a size has at most 51 runs, which take distinct bits of words of 64. A stream names seed, group, pid, dealer, use, block, field and degree in fields of fixed length, and use and block part the deals of one dealer. So no value serves twice. The counts and the order of sharings are those of sections 3.3 and 3.4 of online. Points lie in $`\mathbb{F}_p`$ and in $`\mathbb{B}`$, so three sharings as coefficients are one over $`\mathbb{K}`$, and 51 are one over $`\mathbb{L}`$.

A part leaves out the listed values that only sharings from the count on read. Lemma W3 reads a part in (a) alone: by (P2) a root fixes the leaf at the position of a member, the leaf fixes the part, and part and draft fix all points below the count. Parts (b) and (c) speak of these points and of the whole listing.

(c) The words of a uniform stream are independent, so the kept ones are uniform given the places of the others, and all holders of a key meet the same places. By Lemma 2 of the wedge dealing a listing is uniform given the known values, and the polynomials are uniform given both. Neither claim reads a time. $`\square`$

## 3. The engine

[Theorem C′](pingo-wider-check.md#32-the-coin-on-dealt-bits) speaks of the engine of the dealt file on one program, with $`M = N = 25`$, groups of $`a + 1`$, $`\mathbb{B}`$ for $`\mathbb{E}`$, $`\mathbb{L}`$ for its check ring and $`C^+ = C`$. We show that S 6 is this engine.

**Lemma 2 (supply).** Dealing, streams, message, outputs and slices of S 6 are [the supply of the dealt file](seed-engine-dealt.md#1-wires-and-the-supply) on plain wires and whole elements, under a public rule of the kind that section 3.2 of online names. So Lemma 1 there holds for them.<sup>proof; numbers, lists and open places [computed](../code/calc/variants/dealt_as_specified.py) for $`a`$ from 1 to 6</sup>

*Proof. Runs.* They are those of Lemma 1 (b), all of size $`a`$. A turn lists 11 places in a row, and the next place is the twelfth. So each $`U`$ has 11 distinct receivers, and all dealers of a call have one list, with the next place in place of a dealer on it. The five runs of a plain unit lie in one call and share $`U`$, and a group is one coordinate of these runs. The map from call, coordinate $`J`$ and unit $`l`$ to $`n''w + Jn' + l`$ counts from 0 with no gap and no repeat.

*Streams.* The dealt file has one stream for each group, with positions for each dealer. Here the dealer stands in the input. Streams on distinct inputs are independent, so this renames positions, and a call still names the group whose key it tests.

*Domain and outputs.* The span of $`y, \dots, y^4`$ is a complement of $`\mathrm{GF}(2)`$ in $`\mathbb{B}`$, planes 1 to 4 are the part on it, and to add is to subtract. Bit $`c`$ of $`x^oy^e`$ is the entry $`(c, e)`$ in the matrix of multiplication by $`x^o`$. So the drawn bits are the outputs of a Vandermonde matrix on groups, and the whole values are its outputs on single sharings. On any 13 distinct points the matrix with the powers 0 to 12 is invertible. By the list of drawn values each output serves one use.

*Slices.* A point is the own point plus drafts plus the slice, and the true slice sums what $`j`$ reads of the other dealers. For an owned bit the open numbers are those of step 3 of the dealing. Take a drawn number at the coordinate $`J`$. A place at index $`i`$ of the turn keeps this index under each other dealer, so it reads a listed value exactly if $`i \notin J`$. The next place takes the index of a dealer of the turn, and $`\lvert J\rvert = a - 1 \lt 11`$ leaves an index outside $`J`$. No other place reads. So a true slice is zero in each field that S 6 leaves out. This loses nothing in an honest run, and Lemma 1 there takes any slices. $`\square`$

**Lemma 3 (rounds and check).** The rounds of S 6 are the batch and the check of the dealt file on the program of section 3.2 of online, with each test of [Table B](seed-engine-dealt.md#3-the-check) that this program meets. Theorem C′ holds for S 6 at $`\varepsilon'_{\rm coin}`$, with rows 1, 3 and 4 of the trace in view.<sup>proof; counts, Flip and $`\mathrm{T}`$ [computed](../code/calc/variants/dealt_as_specified.py)</sup>

*Proof. Places.* Table 7 of [the base's specification](../specs/pingo.md#6-the-coins) lists the forms and rounds of [the circuit](pingo-coin.md#3-the-circuit). The map out is bit 0, which is $`\mathrm{Tr}(\theta_0\cdot)`$, so a term is out of $`L_j`$ times form plus mask. Both ends of a pair add the same bits as pads, under a label with the pair, $`r`$ and $`g_{r-1}`$. The program has no input, so the public reply to round 1 is empty. Notes and points stand in the replies to rounds 2 and 4, and no place stands in the last two rounds.

*Tests.* Join is (M1), the first echo (M2), the test of form (M3) with (M4), the stop at a node (M5), the second echo (M6) and the last lists (M7) to (M9). Each MAC names its label, $`i`$, its digest, both ends in order and its words, each with a length, and Join takes this form with no words. A signer puts its own entry into a list, which [the rule on rounds](seed-engine.md#3-a-batch) allows. Round 4 leaves after (M2), round 5 after (M4) and the last list after (M6). Drafts and the addition of slices come before (M1). They send nothing, and the test on lengths and fill bits reads the reply only. So all work on points can move behind (M1) with no change in messages or trace.

*Weights.* Each chunk takes a new $`\alpha_a`$, and a chunk of bits takes four, one for each $`c`$. So distinct rows have distinct pairs $`(a, b)`$. All $`\alpha_a`$ and $`\alpha'_b`$ are 255 bits of their own. Lemmas 3 (a) and 6 (c) of the dealt file use only that a nonzero sum $`\sum\alpha_a\alpha'_bv_{ab}`$ meets a fixed value with chance $`2/\lvert\mathbb{L}\rvert`$ at most. The test of form weighs each coefficient of a whole element as a source over $`\mathbb{B}`$. An element fits exactly if its 51 coefficients do, so Lemma 3 there stands, with the last drawn element as the blind that nothing else reads.

*Batch.* For a weight $`\omega`$ we have $`\mathrm{T}((\omega \otimes \theta_0x)(1 \otimes y')) = \omega\,\mathrm{out}(xy')`$ and $`\mathrm{T}(\omega \otimes \theta v) = \omega\,\mathrm{Tr}(\theta v)`$. Hence $`\mathrm{T}\langle X, Y\rangle - Z`$ is the weighted sum of the rows of all outputs and of the rows $`\mathrm{Tr}(\theta_cx) = 0`$, and $`\theta_1, \dots, \theta_4`$ are a basis of the annihilator of $`\mathrm{GF}(2)`$.

*Flip.* An element of $`\mathbb{L} \otimes \mathbb{B}`$ is $`\sum_{c,z}y^cZ^z \otimes \beta_{c,z}`$, and Flip forms it from the five elements $`\sum_z\beta_{c,z}Z^z`$. This map is one to one, and it turns a factor $`\beta \in \mathbb{B}`$ on all five into the factor $`1 \otimes \beta`$. So five drawn elements give a uniform $`x_0`$ or $`y_0`$ with points at $`1 \otimes (j + 1)`$, and (M8) tests the degree of $`X`$ and $`Y`$ there and of $`Z`$ at $`j + 1`$.

*Levels.* With $`n' = 498n + 3 \gt 64`$ there are three levels or more, $`2 \le b_1 \le 8`$, and the product of the counts reaches $`n'`$. The nodes are 15 distinct elements that act on the left, and the proofs read no more of them. As $`T = 2f + 1`$ and $`\mathrm{T}`$ is additive, the terms of all signers sum to the true reply.

*Notes and labels.* After Game 2 the 32 bytes behind a note are uniform and serve nothing else, so [the paragraph on hashed notes](pingo-wider-check.md#32-the-coin-on-dealt-bits) applies. The proof of Theorem 4 gives (E1) to (E3). Game 1, with Lemma 1 (c) of seeds, makes the 32 bytes of Name uniform and new, the duty on pools in S 11 bars cloning, and pid hashes kid, request and list, which is (E4). No other step uses the seven labels of the engine, which is (E5).

*Trace.* The engine has no loop, since each value in $`\mathbb{B}`$ or $`\mathbb{L}`$ is a fixed string of bits. The tests of row 3 read replies and lists, whose own entries have been sent. So a trace is a function of the view and of the bits of row 4. In the middle game of [Theorem 1 of the dealt file](seed-engine-dealt.md#4-the-theorem) such a test holds exactly if all honest MACs were sent under the tester's label and the reply is their sum with the known ones, and the simulator answers by this rule. The real bit differs only at a sum with an unsent MAC, which the bound holds. A refusal of memory is a stop, which the adversary can also cause by silence. $`\square`$

## 4. Claims and programs

**Lemma 4 (claims).** For a range $`x \ge 0`$ let $`E`$ be $`4x + 1`$ less the squares of its roots. For all residues as entries, twins and $`\kappa_0, \dots, \kappa_{127}`$, the claim of S 7 has

```math
\begin{aligned}
\langle X, Y\rangle - Z = {} & -\gamma_1E_1 + \gamma_{3,1}E_{3,1} + \gamma_{3,2}E_{3,2} + \gamma_4E_4 - \gamma_5E_5 + \gamma_6E_6 + \gamma'_7E'_7 + \gamma_8E_8 + \gamma_9E_9 \\
& + \gamma_7\big(\langle\mathbf{k}, \tilde{\mathbf{O}}\mathbf{a}\rangle + 2^{35} - 2^{36}\psi - 2^{19}\psi_1 - \psi_2\big) + \textstyle\sum_e\gamma_e(e^2 - e) + \sum_t\gamma''_t(y_t + \langle\mathbf{R}_t, \mathbf{x}\rangle - z_t) .
\end{aligned}
```

In S 8 the difference is the weighted sum of $`e^2 - e`$ over the $`n'`$ bits, of the 160 equations on parities and of the 96 rows. In both, $`X`$, $`Y`$ and $`Z`$ are affine in shared values. So Lemmas W4 to W7 hold for S 7 to S 9, once own entries stand as (T2) asks.<sup>proof; both identities [computed](../code/calc/variants/dealt_as_specified.py) on uniform residues</sup>

*Proof.* Both $`\kappa`$ and $`\mathbf{f} = c^\ast c\kappa`$ are self-adjoint, so $`\lVert\kappa c\rVert^2 = \langle\kappa, \mathbf{f}\rangle = \kappa_0f_0 + 2\sum_{t=1}^{127}\kappa_tf_t`$. Now collect the terms of each weight. For $`\gamma_8`$ Table 4 gives $`-4\tilde\varrho\psi`$ less the three squares, and $`Z`$ gives $`4\eta_0 - 4\Theta - 1`$. The difference is $`4(\Theta - \eta) + 1`$ less the squares. The others go alike, and $`x_\ast`$ stands beside 0. Since $`\chi`$, $`o`$, $`c`$, shifts and matrix are public, $`\beta_l`$, $`n`$, $`\eta_0`$, $`r_t`$, $`e_0`$, $`\mathbf{k}`$ and $`\mathbf{f}`$ are affine.

The equations are (R1) to (R11) of [section 3.4 of online](pingo-wider-check.md#34-the-relation-the-rows-and-the-folding), with its centres, and each has a weight of its own. The first call of a proof holds the name, $`o`$, $`\chi`$ and all 405 masked entries, and that of a link holds tr, $`i`$, the root, the parities and all masked values. The calls for tr′ and vw give each check value and each gap in $`\mathbb{B}`$ a uniform weight of its own. Scores lie under $`2^{13}`$ by their encoding and shifts under $`2^{17}`$, as Lemma W4 (b) asks. A half fits its bits: $`S_t \le m + 1`$ and $`2^{n_h + 1} \ge m + 2`$. Keys and pads take one label for each field. A key names vw, keeper and signer, and the pads of a pair are the values of one stream in the order of keepers, which are independent and equal at both ends. This is all that Lemma W5 and Lemma 6 (d) of [the base](pingo.md#5-lemmas) read of them. $`\square`$

Matrix takes column $`j`$ from $`-s_j2^{40}\mathbf{e}_j`$ through the reflections $`t = j, \dots, 0`$, each with the factor $`a_t = 2^{21}\langle\mathbf{w}_t, \mathbf{y}\rangle/\langle\mathbf{w}_t, \mathbf{w}_t\rangle`$, cut toward zero. [The code](../code/glaze/helped/src/dealt/attempt.rs) has two programs for it. The *wide* one forms $`a_tw`$ in 64 bits and inner products in 128. The *narrow* one cuts $`a_t`$ and each entry of $`\mathbf{y}`$ at bit 20 and multiplies the low 32 bits of two factors, read with a sign.

**Lemma 5 (Twist and Matrix).** (a) [Lemma 9 of forms](pingo-code-forms.md#from-the-streams-to-the-kept-vectors) holds with the pair $`(\sigma_1, \sigma_2)`$, uniform in $`[0, 2^{17})^2`$, in place of the shift. (b) The wide program returns Matrix on all vectors that Expand can keep. The narrow one does so if the first entry of each $`\mathbf{w}_t`$ lies in $`[-2^{31}, 2^{31})`$. (c) For one name $`(\mathsf{tr}, b, k, i)`$ this fails with chance under $`2^{-1672}`$ over the four streams under twist. So it fails at some one of the $`2^{560}`$ names with chance under $`2^{-1112}`$.<sup>proof; constants [computed](../code/calc/variants/dealt_as_specified.py) in exact fractions, and (b) run on both programs in words that wrap</sup>

*Proof.* (a) The shifts read the first two words, and Expand starts at the third.

(b) We use [Lemma 8 of forms](pingo-code-forms.md#the-matrix). The sign of the first entry of $`\mathbf{w}_j`$ is $`s_j`$. Before step $`t \lt j`$ entry $`t`$ of the column is zero, so the inner product runs over entries of $`\mathbf{w}_t`$ under $`2^{28}`$, and at $`t = j`$ it is one product in 128 bits. In the wide program $`\lvert a_tw\rvert \le 2^{21}Y \lt 2^{62}`$, and $`2^{21}`$ times an inner product stays under $`2^{95}`$. In the narrow one write $`a_t = 2^{20}a' + a''`$ with $`\lvert a'\rvert \le 2^{18}`$ and $`0 \le a'' \lt 2^{20}`$. Then $`(a_tw + 2^{19}) \gg 20 = a'w + ((a''w + 2^{19}) \gg 20)`$, where the added $`2^{60}`$ and $`2^{40}`$ cancel. An entry of $`\mathbf{y}`$ is at most $`Y \lt 2^{41}`$, so both of its parts have 32 bits, and both sums of 256 products stay under $`2^{57}`$. The only factor that may pass 32 bits is the first entry of $`\mathbf{w}_t`$. The inner product after the last step is not read.

(c) The first entry of $`\mathbf{v}_t`$ is at most $`\lvert x_{t,0}\rvert + \lVert\mathbf{x}_t\rVert + 1/2`$ in size, with $`\lvert x_{t,0}\rvert \lt 7.065 \cdot 2^{28}`$, and a failure needs it to reach $`2^{34} - 4`$. So $`2^{-56}\lVert\mathbf{x}_t\rVert^2 \gt 3241.5`$, which needs $`m \ge 65`$ entries and so $`t \le 192`$. Let $`U = (x + 1)/2^{64}`$ for the first word $`x \ge 2^{28}`$ of a pair. By Lemma 6 of forms the squared norm of the pair, at 28 bits, lies within $`2^{-24}`$ of $`-2\ln U`$. So in a try of at most 129 pairs these values sum to over 3241. For $`0 \lt \lambda \lt 1/2`$ the mean of $`U^{-2\lambda}`$ is at most $`(1 - 2^{-36})^{-1}\int_0^1u^{-2\lambda}du`$, since the integrand decreases. At $`1 - 2\lambda = 258/3241`$ Markov's inequality bounds the chance by $`(1 + 2^{-28})(3241/258)^{129}e^{-(3241 - 258)/2} \lt 2^{-1680.7}`$. A try is dropped only if the product of the $`U`$ over its $`\lfloor m/2\rfloor`$ whole pairs passes $`e^{-m/8 - 2^{-18}}`$. Each $`U`$ has mean under $`1/2 + 2^{-36}`$, so this has chance under $`1/2`$ for $`m \ge 65`$. A kept vector is a try given its test, and $`193 \cdot 2 \cdot 2^{-1680.7} \lt 2^{-1672}`$. $`\square`$

The test for void does not exclude the case. Take one vector whose entries have about one size, beside usual ones. The rotation is not void, and the two programs agree at a first entry of $`2^{31} - 1`$ and differ at $`2^{31}`$.<sup>[computed](../code/calc/variants/dealt_as_specified.py)</sup>

**Lemma 6 (the same integers).** (a) The numbers of Table 1 in S 3 are the constants of the proof. (b) Fix, Latent, Nonce, Score and Rows of S 7 are the programs of [section 3.6 of online](pingo-wider-check.md#36-the-programs), with one spare call in Fix. (c) At an honest signer with regular inputs, on an attempt that is not void and for all coins, test (E) has the verdict of line 4 of the printed Entries. If it passes, the entries are the printed ones.<sup>proof; (a) and the ranges [computed](../code/calc/variants/dealt_as_specified.py)</sup>

*Proof.* (a) is a comparison with Tables 2 and 3 in [section 3 on keys](glaze-helpers-whole.md#3-the-rows) and a run of the formulas at rational bounds on $`\ln 2`$. That section shows the premises of Lemmas W4 and W9 and the constants for cells of 11 bits. (b) The changed lines are printed alike, and nothing reads the base's $`u`$. [Lemma 2 (d) of seeds](pingo-helpers-as-specified.md#3-keys) gives Table, Scan, Shape and the test in Score.

(c) Test (E) holds line 4. For the converse, $`\chi`$ is formed as the mask xor the twins, (R7) holds by the way $`\psi`$, $`\psi_1`$ and $`\psi_2`$ are cut, and Lemma W9 (b) gives all other equations once line 4 has passed. A build may test them as ranges. [Lemma I on the key check](pingo-fixed.md#3-the-programs) gives $`0 \le \tilde{B}^2 - \lVert\kappa c\rVert^2 \lt 2^{40}`$. The number $`o + \rho - n - 2^{12}`$ is a multiple of $`2^{13}`$, and 0 or $`2^{13}`$ at $`\lvert n\rvert \lt 500`$. The products in (R3), (R4) and (R7) lie in $`[0, 2^{32})`$, the two numbers of the pad under $`2\tilde{B} \lt 2^{22}`$, and $`\Theta \pm \eta`$ both lie in $`[0, 2^{28})`$ exactly if $`\lvert\eta\rvert \le \Theta \lt 2^{27}`$. $`\square`$

## 5. Proof of Theorem 1

**Lemma 7 (layouts and trace).** (a) After Game 2 the layouts can give way to the printed programs on a tape, with the printed trace and the spare words in view. This is exact. (b) With the traces of steps 1 to 9 in view, Games 1 to 10 in [the proof of part (b)](pingo-wider-check.md#4-the-theorem) hold at their prices, the first two on layouts.<sup>proof; the guess in row 8 [computed](../code/calc/variants/dealt_as_specified.py)</sup>

*Proof. Games 1 and 2* go as in [Lemma 4 of seeds](pingo-helpers-as-specified.md#4-signing). Their stops also cover the fresh bytes under the bytes 8 to 11 of draw and the seeds behind deals, MACs, keys and pads. These serve as inputs of calls only: by (F2) and (F3) a position or a value that shows reads outputs of such calls, and no bit of these bytes and seeds.

(a) This is the hop in the proof of [Theorem 2 of forms](pingo-code-forms.md#1-layouts), under static corruption. The streams under draw, sample and round are uniform and read by their own step only, by (P3), since K3 hides the own seed. The second read at Commit is the same run of Fix, which takes no input. Each part of an input carries its length, so inputs of five and of six parts differ. Each names its pool, party and byte, and its block if it has one, so a stream meets one list of inputs by (P1). The inputs are regular by K5, by induction on the steps, and since Steer gives an admissible pick or none on each $`\mu`$. For Rows fix the table of $`\mathsf{H}`$ under dealt-rows and dealt-link-rows. The stream of the step is independent of it, the inner loops end with chance 1 and the outer loop has a bound, so Lemma 1 of forms applies on each table.

(b) from Game 3 on. Up to the game that aborts on a value, honest code forms it as it forms a reply. Only steps 3 to 9 read owned bits or their points, after a pass, so the environment of Theorem C′ keeps its rule, and Lemma 3 gives Game 3.

*Row 1.* A sent value is a reply. The value $`\chi`$ shows and stays unsent only at a failure of (C9) or (D3). These are the aborts of Game 4 on entries and rows, which it drops after $`\chi`$ has become uniform.

*Row 2.* Game 4 draws the digests of leaves in step 3, as in [Lemma 2 on counts](pingo-counts.md#3-proof-of-theorem-1). In its last change it draws each honest listing when the deal is formed, by Lemma 1 (c), and runs the tree on it. Values $`r(0)`$ and the points that it hands out are independent of the listing, so masked entries are drawn as before. A known root serves no other place, since leaves, nodes and roots name the dealer. At the place of its dealer a foreign root changes lst, tr′ or vw against those of the dealer, so no view closes on it (Lemmas W2 and W6 (b)), and what others send on it stays under the pads with the dealer.

*Row 3* follows from public values and the answers of calls on them. (T1) reads a part and a root from the request, (D7) reads roots from lst, and (D2) and (C7) read the own $`s_i`$ and sd, which have left.

*Row 4* is Lemma 3. *Row 5* is the abort on Lemma W9 (b), and a constant by Lemma I.

*Row 6.* Game 6 takes the order of [the paragraph on counts that show](pingo-fixed.md#5-what-must-run-in-constant-time), with the limbs for $`u`$ and Lemma W9 (c) for [Lemma F](pingo-fixed.md#4-exact-draws). A signer commits only after it has sent $`s_i`$, so its attempts count in $`Q_a`$.

*Row 7.* From Game 2 on, draw the places of each hidden stream at its first honest read, by Lemma 1 (c). Lemmas W3, W5 and W7 speak of the values kept.

*Row 8.* By Lemma W9 (d) these values have fixed distributions, so Game 4 draws them, and it reads the refused bytes of the kept draw off the stream of $`h_0`$. It then drops the calls of dropped draws. Given the first row that fails, the mask of this row is uniform on $`2b_0`$ values and each other mask on $`46b_0 + 1`$ or more. A call names one proof, which drops under $`2^{13}`$ draws, so it holds such an input with chance under $`2^{-2400}`$. This is within the $`Q_h2^{-2000}`$ of Lemma W4 (c). $`\square`$

*Proof of Theorem 1.* Start in the real game, with four changes.
1. Apply [Lemma 1 (a), (b) and (d) of seeds](pingo-helpers-as-specified.md#2-first-hops). The tests that this form adds on values of row 3 are among those named under (a): (C1), (C14), (A5) and (C7) on the own sd.
2. *Own entries.* The party in between puts the values that a signer has sent into each list at its place. Then the tests of (T2) pass, and all hashes read the same inputs. The printed test for void passes at the own place, since (C8) refused a void attempt and (C12) fixes $`k`$.
3. *Programs.* [Theorem 5 (a) of forms](pingo-code-forms.md#5-twist-and-matrix-in-doubles) gives Twist. Stop if the table of $`\mathsf{H}`$ under twist fails the condition of Lemma 5 (b) at some name, at $`2^{-1112}`$. Put the printed Matrix in all builds, and drop the stop. Lemma 6 gives the printed programs, Shape with (K1). Drafts may be formed at any time, since they show row 7 only.
4. *Narrower choices.* A key that the caller loads, all holders as signers, blocks of one size and $`a \le 6`$ are choices that Theorem 4 leaves to the adversary or to the description.

Now the parties run the protocol of Theorem 4 on the deals of Lemma 1, the engine of Lemmas 2 and 3 and the claims of Lemma 4. Game 1 takes Lemma 1 (c) of seeds. Game 2 takes Lemmas 2 (b), (c) and 3 there for key generation, Load and derivation, [on the form 2](pingo-helpers-as-specified.md#3-keys). It makes $`s_i`$ and the bytes behind a note uniform, as online says. Lemma 7 gives the rest.

*Room.* The new terms are $`Q_h2^{-320}`$ for Name, $`Q_h2^{-424}`$ for SampleInBall and ExpandA, and $`2^{-1112}`$. Game 4 charges a call $`5^{-96} + 2^{-235} + 2^{-400}`$ in Lemma W7, $`2^{-239}`$ for the keys of a keeper, $`2^{-256}`$ or less for each other stop and $`2^{-2000}`$. These leave over $`2^{-227}`$ under $`2^{-222.8}`$, and $`R \ge 1`$. $`\square`$

The new terms in calls are unions over calls, so [the bound past the cap](hash-query-cap.md#4-pingo) on $`Q_h`$ stands as it does for Theorem 4, with $`Q_h^82^{-1807}`$ more in $`\varepsilon'_{\rm coin}`$ for the hashed notes.

**Table 2.** The rows of [Table 7 of the specification](../specs/glaze-helped-dealt.md#12-where-this-form-departs-from-the-proof). [Table 2 of seeds](pingo-helpers-as-specified.md#4-signing) has the rows that S 12 takes from the other two specifications. Read it with Lemma 6 (a) and (c), Lemma 7 and Lemma 5 of this file in place of its Lemma 2 (a), the claim on Entries, its Lemma 4 and Theorem 5 (b) of forms.

| Departure | What covers it |
|-|-|
| $`a`$ up to 6; no set-up; key, signers and sizes | change 4; Theorem 4 |
| the test of the level | Lemma 2 (b) of seeds |
| own entries; (D8) at other places only | change 2; Lemma 3 in the engine |
| $`s_i`$ and notes from draws | Game 2; Lemma 3 |
| drafts and slices before (M1); chunks of weights | Lemma 3 |
| a stream for each group and dealer | Lemma 2 |
| one label for each field; pads in one stream | Lemma 4 |
| the spare $`u`$; test (E) | Lemma 6 |
| the number in the bytes of Name | Lemma 1 (c) of seeds, and the room |
| two programs for Matrix; doubles in Twist | Lemma 5; change 3 |
| short parts | Lemma 1 (b) |

## 6. The code

The game uses random oracles, while [the refinement proofs](../lean/ties/Refine/PingoHelped/Dealt.lean) are stated for fixed functions. Texts in Lean sit between the two. No refinement proof covers four parts of the crate:

- the engine;
- `make` and `drafts` of a deal;
- `matrix`;
- rounds 2 to 5 of key generation at these parameter sets.

For the first three, Lean constrains only lengths and sizes, so zero masks and a zero matrix would satisfy its claims. For this reason, the proof takes what these parts compute as a premise.

**Corollary 2.** (a) Read the texts of Table 3 with the oracles in place of cSHAKE256 and SHAKE, with the traces of Table 1, and with the values that (V1) and (V2) name for the four parts, ML-KEM-1024 and ML-DSA-87. Then they are builds of the form, so Theorem 1 holds for them. (b) Take a build of the crate with no feature, on words of 64 bits and under the premise on doubles, and five more premises.
- (V1) *The four parts* never panic. On all inputs the engine gives the messages, verdicts, bits and points of S 6, `make` and `drafts` give the values of S 5, `matrix` runs one program of Lemma 5, and the rounds give the messages, record and string of S 4.
- (V2) Its calls into ML-KEM-1024 and ML-DSA-87 compute the functions of the standards, at the code's bounds on loops.
- (V3) cSHAKE256 meets [Prompt](../lean/ties/Refine/Pingo/Statement/Draws.lean "Prompt"), a bound on steps: the waiting line of the rounding ends within $`2^{56}`$ turns, for all strings of 64 bytes and all centres below $`2^{110}`$. Under the narrow program it also meets the condition of Lemma 5 (b) at all names.
- (V4) Time and addresses show only functions of the values that row 3 names, here and in seeds, and of those that the source marks as open.
- (V5) The compiler, the translation to Lean and its models of library calls keep the values that the source computes.

Then its calls for key generation, Load, `Store::dealt_key` and the pool of the module dealt, but for `stored`, give the replies of these texts at cSHAKE256 and SHAKE, on any bytes, and they show no more than (F3) allows.<sup>proof, on the refinement proofs below and under (V1) to (V5)</sup>

**Table 3.** The texts, and the refinement proofs from the translated code to them.

| Part | S | Texts and claims in Lean |
|-|-|-|
| fields, encodings, draws from streams | 2 | [fields](../lean/ties/Refine/PingoHelped/Statement/DealtFields.lean "Refine.PingoHelped.Dealt.fields") |
| long-term keys, descriptions, level, round 1 and Load | 4 | [Loads](../lean/ties/Refine/Pingo/Statement/Keys.lean "Refine.Pingo.keying, Refine.Pingo.stored"), [planning](../lean/ties/Refine/PingoHelped/Statement/Heads.lean "Refine.PingoHelped.planning"), [keying](../lean/ties/Refine/PingoHelped/Statement/Keys.lean "Refine.PingoHelped.keying") |
| numbers; seeds, share and shape of a key | 3, 4 | [Shaping](../lean/ties/Refine/PingoHelped/Statement/DealtRows.lean), [keys](../lean/ties/Refine/PingoHelped/Statement/DealtKey.lean "Refine.PingoHelped.Dealt.keys") |
| runs, parts, trees, (T1), names | 5, 9 | [dealing](../lean/ties/Refine/PingoHelped/Statement/DealtDeals.lean "Refine.PingoHelped.Dealt.dealing") |
| Fix, Twist, Latent, Nonce, Score | 7 | [draws, ownCalls](../lean/ties/Refine/PingoHelped/Statement/DealtOwn.lean "Refine.PingoHelped.Dealt.draws, ownCalls") |
| Steer and its test | 7 | [OwnSteers](../lean/ties/Refine/PingoHelped/Statement/DealtDesk.lean "Refine.PingoHelped.Dealt.desk"), on [the text, Picks and Admitted](../lean/ties/Refine/Glaze/Statement/Parts/Steer.lean "Refine.Glaze.steering") |
| Entries, Rows, claims, Fold, Point | 7, 8 | [proofs](../lean/ties/Refine/PingoHelped/Statement/DealtProofs.lean "Refine.PingoHelped.Dealt.proofs") |
| the steps, each once and in order | 9 | [the text](../lean/ties/Refine/PingoHelped/Statement/DealtSteps.lean), [session](../lean/ties/Refine/PingoHelped/Statement/DealtCalls.lean "Refine.PingoHelped.Dealt.session"), [rules](../lean/ties/Refine/PingoHelped/Statement/DealtRules.lean "Refine.PingoHelped.Dealt.rules") |

Bounds on steps and bytes underlie these proofs. The texts of SampleInBall consume at most 256 bytes of the stream and, if these are exhausted, finish with a short challenge ([bounds](../lean/BOUNDS.md#s3)). The rounding gives none past $`2^{56}`$ turns, and (V3) takes as a premise that it ends before ([bounds](../lean/BOUNDS.md#s38)). The nonces on dealt masks stand under the same premise as Pingo's ([bounds](../lean/BOUNDS.md#s40)).

*Proof.* (a) The texts are the named sections, by reading, and they compute in exact integers. They leave out the test of the level, which passes by Lemma 2 (b) of seeds. The text of the steps takes draws, rotation, steering and score as parameters, and we put in the programs of the rows above it in Table 3. The test of Steer sums the squares of all coefficients of $`cc^\ast`$ and takes $`49^2`$ off. At full weight this is twice the base's sum, so its $`44.76^2`$ is the base's bound of 1,001. The texts stop SampleInBall and ExpandA where (F1) allows, and go on with a short challenge or with zeros. This is (F1).

The texts read private draws in a fixed order of loops, each call on the next unread bytes. Step 3 reads Fix, the limbs in three bytes each and the salt, attempt by attempt. Steps 5 and 7 are those of [Table 1 of forms](pingo-code-forms.md#2-the-layouts-of-the-code), and Rows reads four bytes a try, for all 96 masks in each turn. So positions follow from tallies and void attempts only, which gives (F2). The later calls of Coins form a string under the byte 11 too, and drop it unread. A text gives no value where a line passes $`2^{56}`$ turns, which is an early end at a point that tallies fix.

(b) *Replies.* By (V5) the claims on the translated code hold for the build. The claim session takes draws, rotation, steering and score as any functions that the crate's calls compute, and ownCalls gives such functions for each key from `dealt_key`. A call of the crate is itself a function, so these are the ones that draws and OwnSteers name, on the samplers and the table that keys gives. The premise Proposes is Theorem 5 (a) of forms. The premises on engine, `make` and `drafts` follow from (V1). That on `matrix` asks for entries under $`2^{25}`$, which Lemma 5 (b) and Lemma 8 of forms give under (V3). The claims take an allocator that never refuses, and a refusal is an early end.

*Time.* Table 1 holds each value that `src/dealt` and the parts that it calls mark as open, but for the verdicts of lanes with no place in the rounding, which are spare words. Checks for overflow read secrets, and by the claims of no panic and (V1) they always pass. Key generation and Load are as in [Corollary 2 of seeds](pingo-helpers-as-specified.md#5-the-code). $`\square`$

For a random oracle the two parts of (V3) fail with chance under $`2^{-2^{56}}`$, by [the remark on Prompt in forms](pingo-code-forms.md#2-the-layouts-of-the-code), and under $`2^{-1112}`$, by Lemma 5 (c). Lemma 8 treats the steps under (V1) that the source computes in another way than the text, and limit 2 says what the rest stands on.

**Lemma 8 (other steps).** (a) *Deals.* [wedge.rs](../code/glaze/helped/src/dealt/wedge.rs) forms listings, drafts, $`r(0)`$ and $`r(i)`$. (b) *Levels.* [check.rs](../code/glaze/helped/src/dealt/engine/check.rs) forms the weighted sums, the messages of all levels and the last list. (c) *Keys.* The check in round 3 of key generation is that of a derivation.<sup>proof, on the steps as the source writes them</sup>

*Proof.* (a) Read $`w`$ as an alternating tensor on the receivers, as in the proof of Lemma 2 of the wedge dealing. Then the listing is $`\Gamma(w)`$, a draft is $`\Gamma(\iota_rw)`$, and the value at $`x`$ is $`\Gamma(\sum_r\ell_r(x)\iota_rw)`$ over the receivers outside $`U`$. The code renames the receivers, members of $`U`$ first, with the sign of each sorting. It applies $`\Gamma`$ as a product of 13 maps, each of which puts one column for the highest symbol $`r`$ that is left: $`\mathbf{e}_A \wedge \mathbf{e}_r`$ goes to $`\sum_{i \notin A}(\mathbf{h}_r)_i\mathbf{e}_A \wedge \mathbf{e}_i`$, with the sign for the members of $`A`$ above $`i`$. A sum modulo $`p`$ gathers at most $`13 + 13 \cdot 6`$ terms under $`2^{88}`$ before it is reduced, in words of 128 bits. A stream with a refused word among the first ones is read again word by word.

(b) A sum of $`\alpha'_bx_b`$ over a chunk is formed plane by plane, by linearity over $`\mathrm{GF}(2)`$. Cut $`X`$ and $`Y`$ into the $`8b_1`$ blocks of the second level. The code forms $`\mathrm{T}((1 \otimes L_j)\langle X_i, Y_l\rangle)`$ for all pairs of blocks, where a product gives its weight times bit 0 of $`L_jxy'`$, and it adds the last three entries apart. They stand at three distinct positions of a block, which has eight or more. The form is bilinear over $`\mathbb{L}`$, so the values at the nodes of both levels are sums of these terms under the weights of nodes and of the first coin. From the third level on it follows the text.

(c) Both run Shape at the scale $`2^{10}`$ on the numbers that `Row::shaping` gives, and Shape reads a parameter set through $`\tilde{B}`$, $`V_1`$ and $`V_2`$ only. $`\square`$

## 7. Rules and limits

The proof depends on these rules of the specification:

- *Equal matrices.* All honest checkers must hold points of one polynomial. A single false entry at an honest checker [reveals a coefficient of an honest κ<i>c</i>](../specs/glaze-helped-dealt.md#11-what-opens-and-what-the-caller-must-ensure). Lemma 5 consequently protects a secret. Its role goes beyond ensuring progress.
- *All masks are drawn afresh in each turn of Rows.* Lemma W9 (d) requires independent draws, whereas [a mask that is kept](pingo-wider-check.md#6-rules-attacks-and-limits) is not uniform. This is why (F2) lets Rows read other positions but does not let it run another program.
- *A failed Prove consumes its block.* The bits $`\chi`$ are disclosed before (C9). Two values under one list of twins would expose the XOR of two masks.
- *Five runs on one list $`U`$, and the next place.* Each output combines all five members and all dealers. Under any other list, a true slice may be nonzero in the omitted fields. In that case the honest signers' points no longer lie on their polynomial.

The results have the following limits.

1. *Time.* We assume that a build reveals no more than Table 1. The assumption covers the compiler, the processor and the ML-KEM crate, as in [limit 1 of seeds](pingo-helpers-as-specified.md#6-rules-and-limits). [A check](../code/ct.sh) searches the paths it executes for additional branches and addresses. [The program that it runs](../code/glaze/helped/examples/ct.rs) runs this form among seven holders, with the test feature enabled.
2. *The four parts.* (V1) protects secrets, since a slip that reuses a mask or a bit of a stream can pass all honest runs. Besides Lemma 8, (V1) is justified by reading and by [a second program](../code/glaze/helped/reference). That program implements the text of the specification, and it replays [honest runs](../code/glaze/helped/vectors/dealt.txt) of a build with the test feature. Among 25 holders these runs take keys from a dealer, 11-bit cells, $`a = 2`$ and 4, and pools of 42 attempts. Consequently the replay exercises rounds 2 to 5, and a second call within a turn, only on the small parameter sets. It encounters no false reply, no word at or above $`p`$ and no pool of more than 1,024 attempts. [Two runs among 25 on generated keys](../code/glaze/helped/vectors/dealt-generated.txt) fix the output of [the build with no feature](../code/experiments/helped-without-dealer/tests/dealt.rs), but the second program does not replay them.
3. *Texts.* The texts in Lean are checked against the specification by reading, and Lean plays no game on them. The assumptions of (V2) are given in limit 2 of seeds.
4. *Other programs.* S 7 permits alternative programs for Fix, Latent, Nonce and Score. Any such program must itself establish the premises of Lemma W9 (b) and (c).
5. *The model.* The model is unchanged from Theorem 4: static corruption, classical queries, one description, no state reset or cloning, and no known bytes at Name, nor repeated ones but under the number of the remark on sources. It does not cover the two small parameter sets or the dealer used by the tests. Further files extend Theorem 1 to [adaptive corruption and the strong form](pingo-helpers-notions.md#5-the-specified-forms-and-limits), to [quantum queries](pingo-dealt-quantum.md#1-the-theorem) and to [several descriptions on one seed](pingo-helpers-committees.md#1-the-game-and-the-theorems). With several descriptions the test of (C14) on did is [needed](pingo-helpers-committees.md#3-words), either as [the crate performs it](../code/glaze/helped/tests/lists.rs) or as a note of the caller in its place. Per limit 4 of seeds, an approval and the signature on kid count from the call onward.
