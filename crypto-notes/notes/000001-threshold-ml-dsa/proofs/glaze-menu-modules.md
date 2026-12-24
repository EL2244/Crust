# Glaze by the number present, with no ring and no mark on partners

Table 1 and Theorem V, given here, are the basis of [Glaze on a menu in fewer rounds](glaze-menu-rounds.md). This file builds on [the menus](glaze-menu.md) and [links in memory](glaze-lasting-links.md).

Glaze's [joined menus](glaze-menu.md#9-the-join) allow any 17 or more of 25 parties to sign for ML-DSA-65's verifier with no dealer. Their set-up assumes ring-LWE. Their stores also hold marks on partners, that is, written verdicts that must never be rolled back. Here we port the menus to [the set-up with no engine](glaze-lasting-setup-modules.md) and, in one of two forms, to [links in memory](glaze-lasting-links.md). After the port, the core (the distribution of the signature) and the machinery that computes it both rely on rung 3, module-LWE at distributions or sizes other than ML-DSA-65's. The form with links never writes a verdict on a partner. Its set-up is larger, however, and each restart requires new links.

The results are the following.

- Table 1 lists each input that differs from the bases. For form (b) it also fixes the ends of links, together with the rule that a party pins its ends in the act by which it sends its nonce.
- By Lemma V1, Theorem N5 and Corollary N7 remain valid, with free places and summed differences, for every family of links satisfying (L1)–(L4) with $`\varphi = 1`$.
- Theorem V extends Theorems M2 and U of the menu file to both forms, with the changes stated explicitly. Ring-LWE enters no term of the result.

We work in the model of the theorems being modified, with static corruption, classical queries and dealerless key generation. The proof of Theorem V consists of modifications to the proofs of the statements it cites, and relies on the premises of those statements. Form (b) adds premises about counts, which the caller maintains.

*Words.* The *host* is [the signer beside the coordinator](glaze-menu.md#8-a-host-tests-first), on a row that has one, and not, as in other proofs, the machine or program that runs a party.

## 1. Setting

MN is the file on menus, and we use its short names G, LP, SA, SS and Y. SM is the set-up with no engine. AF is [the file on the anchor](glaze-lasting-anchor.md), and KF is the file on links. Statements keep the names they have in their files, where *Lemma M1 of MN* and *Lemma M1 of KF* are different statements. Lemma V1 and Theorem V are those of this file. Menus, rows and classes of keys are those of Tables M3 and U2 of MN.

**Two forms.** Both forms take samples and the first column of Table 2 of SM, at $`(r, \mathsf{k}) = (18, 32)`$.

- *Form (a), with marks.* All $`N`$ parties run the set-up of SM. Sessions and marks are those of MN.
- *Form (b), in memory.* A set $`S_0`$ of $`T`$ or more parties runs the set-up as in Corollary SM8, at the line $`q = 2^{10}`$ or $`2^{20}`$ of Table 2 of KF. It then makes an anchor run, and the other parties join. Sessions are the anchored sessions of KF.

**Model and assumptions.** We take those of Theorem U, without ring-LWE. In form (b) we also drop the marks on partners (the paragraph *Marks* of LP). We add $`\mathsf{MLWE}_{\rm set}`$ and $`\mathsf{MLWE}'_{\rm last}`$ of SM. In form (b) we also add module-LWE at the widths of [the base transfers](nunatak-ot.md#3-the-base-ot-and-the-whole-bound), for links on fresh transfers. All of these are at rung 3.

**Premises on counts in form (b).** A caller keeps its starts of set-ups and joins within $`R_{\rm s}`$. No step keeps the count $`q`$, so it rests on the caller. The count $`q`$ bounds the starts of links of each ordered pair, tied ones among them. Apart from those, it bounds the set-ups of transfers, turns and first halves of a pair, in both directions together. Failed and stalled ones count in both bounds, over all processes, stores and set-ups under the key. No verifier's end or holder's half is copied, stored or read.

## 2. What changes

In form (a), no step of key generation, session or signing changes. In form (b), the changes of AF and KF hold beside those of MN, and one step needs both. With summed differences, step 3 is that of AF, and step 5 lists the three claims

```math
\chi\big(\mathsf{fr} - \mathsf{G}\langle\mathsf{a}, \lambda_j\mathsf{x}_j\rangle - \mathsf{G}'\mathsf{A}'\lambda_j\mathsf{x}_j\big) .
```

**K4** asks that the claims of all partners add up to $`\chi(\tau_h - \mathsf{sd} + \mathsf{y} - \mathsf{fr})`$. Here $`\tau_h`$ is the target of AF, and $`\mathsf{y}`$ and $`\mathsf{fr}`$ are the party's own.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| take a description, in each role; Load | version | tested | a one-byte value for this file, which every other file refuses; in MN's tables it stands for the version of MN |
| | form: (a), or (b) with its line | picked | one of three numbers in the description; cd hashes it as its last field, so kid names it; it forms the whole row start of Table 1 of SM, with readings (c) and (d) of LP; in (b) it also forms it with readings (vi) and (vii) and any one set of (v) and (viii) to (xii), fixed for this number under its version; there reading (iii) is the rule *One verdict* of SA and stays; the number stands for the record in this row and in both rows form of AF |
| set-up, join, anchor run, meeting: start | key; $`T`$, $`N`$, members | formed | the class of the key that passed Load; in (a), all $`N`$, and the words *anchor*, *join* and *meet* are refused; in (b), $`S_0`$ or $`S`$ is picked as in AF, and no step reads the size of a row |
| set-up | all other fields | as the base | Table 1 of SM, and in (b) Corollary SM8 |
| load, drop, erase, write of an end (b) | store, ends, halves | as the base | section 3 of KF, with its paragraph on the row *drop*; no list of marks, no verifier's end and no holder's half is written or asked for |
| Keys, Load | the mark of a stop, the mark that ends a key | trusted | as in G and Table D1, in both forms; these are not marks on partners; they stay on disk and are never rolled back |
| task (b) | store, anchor | picked | as in AF, approved with row, $`S`$ and fields; the task names both |
| | ends | formed; picked | rows *session, 0* of KF, for all $`\lvert S\rvert - 1`$ members; **the party pins its own ends in the act that sends its nonce,** also where nonces are collected ahead, for the session, its pool and each call; the 16 bytes for a partner travel beside the nonce to that partner alone, and enter neither sid nor digest; the tests on marks of Table M1 fall |
| 1 (b) | class; $`\mathsf{y}`$, $`\mathsf{fr}`$, sums $`\mathsf{sd}`$ | formed; free | the rows of the class, plus two more with hashed projections, as in AF, and as many masks, free places and differences |
| 2, 3 (b) | $`\mathsf{G}'`$, pad, $`\mathsf{Z}`$ | as the base | AF with its row on levers; K2′ and K3′, with $`\lvert S\rvert`$ from the row |
| 5 (b, S) | claims, weights, target | tested; formed | Table E2, with the weights and target above, from the pinned anchor and memory; $`\chi`$ as in Table 1 of Y, from the party's own digest after step 3, which holds $`\mathsf{Z}`$ |
| each digit test (b): 5, Check, 9, Answer | hash | tested | first the tag, on both names of the pair; the pinned end has not ended; a *verdict* of KF replaces the test and write of marks; a failure ends the end, with each session, pool and call that pinned it |
| places (b) | labels | formed | all labels of a session or an anchor run are those of MN and SA, and name no link, as in reading (vi) of SM; a chunk has no label; the stream of a dither also names both links, at the prover alone |
| 8, 9 (b, K) | counters on the key, $`\mathsf{tg}_c`$, held leaf | formed; tested | as in Table E2, on the pinned ends; the string of their tag holds both names; they end with the pool, and no newer link takes them over |
| host (b) | process | trusted | the process that acts as host of the row holds its own ends as verifier, and shares none with another process of the party |
| restart (b) | none | formed | as in KF, whose counts are those of meetings; pools, kept values of Keys and held leaves are lost too; the counts of a signer's starts, of set-ups and joins and of runs of key generation stay on disk and are never rolled back |
| coordinator (b) | 16 bytes for each pair; fields of step 3 | free | it relays them and sums $`\mathsf{Z}`$ modulo $`Q`$; it calls sets whose members name ends for all others |

**Table 1.** The [inputs](../specs/definitions.md) that differ from those of Tables M1, O1, S1, C1, D1, T1, E2 and U1 of MN, from Table 1 of SM and of AF, and from Table 1 of KF. Among the tables of MN, MN's own order stays. In (b), the paragraphs *Sessions* and *The set-up* and section 3 of KF go before Table 1 of AF, Table 1 of SM and all rows of LP, its set-up and SA that MN keeps, and rows and words that fall there fall here. Where two tables still name one field, the tests of both hold, and where they differ this table decides. Refusals act as in the bases.

## 3. Lemma and theorem

**Lemma V1 (summed differences on an anchor).** From Game A″ on samples, Theorem N5 and Corollary N7 hold with free places and summed differences, at the terms of Corollary N7, on each family of links that meets (L1) to (L4) with $`\varphi = 1`$.<sup>proof, given Lemmas E1 and E2, Theorem N5 and Corollary N7</sup>

*Proof.* The proof uses Lemmas E1 and E2, Theorem N5 and Corollary N7.

*Free places.* Lemma E1 reads an honest prover in the uniform game. There a sample has one hint for each verifier, since a session pins one link for each partner. For a cheater, the value at a place is read on the link that the verifier pinned. So it may differ between verifiers, as for all samples.

*A bad run fails.* Fix an honest $`h`$. Form the $`\mathsf{y}^J`$, $`Y^J`$ and $`\zeta^J`$ of Lemma E2 on the values of its links. Pins precede Upload, and samples and sums stand in the digest after Upload.

So these vectors, and the $`\mathbf{x}`$ of Lemma N3 (b) of AF, are fixed before the piece of $`h`$ in toss 1 opens, or before a hashed $`\mathsf{G}`$ and $`\mathsf{G}'`$. The one exception is the quotient $`\mathsf{qu}`$, which Corollary N7 bears. A listed claim that passes at $`h`$ is true on these values.

So K4 says $`\chi\mathsf{e} \equiv 0`$ for the vector $`\mathsf{e}`$ whose vanishing gives the congruence of Lemma N3 (b), and $`\chi`$ hashes $`\mathsf{Z}`$. It names no verifier. So the term $`Q_hQ^{-3}`$ of Lemma Y5 counts once for each of the $`m`$ parties, inside the slack of $`\varepsilon_{\rm chk}`$. The seeds of the rows of $`\mathsf{G}'`$ and of the two further rows raise the 100 of Lemma Y5 to 204, inside the same slack. Lemma 3 (b) is read at the party that accepts, where $`\xi^{(h)} = 0`$ off the loss.

*What honest messages show.* Hand out the vector under $`\chi`$ of each $`i \in H`$ that sends step 5. While one member has not sent, these vectors are uniform through the values at free places. Once all have sent, each has passed the echo on the digest after Upload and has sent its field of step 3. Their pads read one digest, so the total of the $`\bar{\mathsf{z}}^{(i)}`$ shows. This total is the value that the proof of Theorem N5 reads.

The total of the vectors is this value, less $`\mathsf{G}(\mathsf{ct}^{(i)} - \mathsf{pad}^{(i)})`$ over $`H`$, and less the total of the differences and known pads. Draw that last total in place of the total of the $`\mathsf{fr}_i`$. Then the mask $`\mathsf{y}`$ of $`i_0`$ is read by its hint only, as Lemma N4 asks.

Verdicts read sent values, $`\mathsf{Z}`$, $`\mathsf{t}'`$, digits and known values. Check reads no anchor. $`\square`$

**Theorem V.** Take a menu of Table M3 or U2 of MN and the tasks that Theorem U admits.

(a) In form (a), Theorems M2 and U hold with Theorem SM6 for Lemma X8, with $`\mathsf{MLWE}'_{\rm last}`$, and with no term $`\mathsf{Trap}`$.

(b) In form (b), they hold with all changes of Theorems N5 and M5 and of Corollaries SM7, SM8 and N7. Among these changes are:

- the counts among sets $`S_0`$;
- $`e^{0.01}\eta`$ for $`\eta`$;
- the errors of Corollary N7 for a run;
- the $`\varepsilon_{\rm col}`$ of Lemma M2 of KF;
- the terms for links of Theorem M5, with 1.12 for 1.001.

Rows, the loss of the core and the count of attempts stay as in MN: for one description, each $`Q_{\rm p}`$ with $`mQ_{\rm p} \le 2^{72}`$ and each $`R \le R_0`$ is admitted, and rows and figures are sized for one run of key generation and $`2^{44}`$ attempts of each party. No term reads ring-LWE.<sup>proof</sup>

*Proof.* The proof is given as changes to the proofs of the statements that it names, and holds at their premises.

(a) The proof of Theorem M2 reads the set-up through Lemma X8, with $`T`$ and $`N`$ from the class. Theorems E, D2 and T2 read no set-up. Parts (b) to (d) of Theorem SM6 stand for each set of $`T`$ or more, and only the hop reads part (a), as in Corollary SM7. The version bars pools on session keys and set-ups of other forms, which is its premise. A version and a number are strings under did and cd, which Lemmas M1 and O1 of MN read as they read the others.

(b) Consider the proof of Corollary SM8, with readings (vi) and (vii) and the others that the number names; its paragraph on readings and Lemma Q9 bear these. It gives Game A″ with (L1) to (L4) and $`\varphi = 1`$. Lemma V1 and the steps below read only pinned ends and the pinned anchor, so (viii) to (xii) change none of them.

KF leaves out the levers. But Lemmas Y1 to Y5 read a link only through Lemmas X5, X6 and X9, and Theorem Y only through the count $`\iota_{\rm X}`$, which Theorem M5 extends. So Corollary N7 holds on these links, and Lemma V1 adds free places and sums. Lemma E3 reads no link.

*Values of a cheater.* Let $`h(j)`$ be as in Corollary N6. It is among the $`T - 1`$ verifiers of $`j`$ at each size, and it pinned its link before the list. Read Lemma X13 at $`h(j)`$. Do the same for the leaf of the key in Lemma E4, for the event $`\mathcal{E}'`$ in Lemma C3, and for base and rules of a corrupt host in Theorem T2.

The log fixes these samples when the list completes, and link and samples fix their values. So the trial of a corrupt host is still fixed before the toss. Counters come later and move no value. At a release, $`h(j)`$ has answered.

*Honest provers.* A place of the key carries one set of counters for each verifier. Counters are formed once for a pool and verifier, on the pinned end, also where a cheater holds a newer link. So Lemma M3 of KF counts all hints.

*Verdicts* run under one lock and show nothing before the act is over. This is what the proofs of Corollary 1 of SS and of Theorem E read of the serial act with marks. A refusal by an ended link follows from sent bytes and digits.

*Counts.* Anchor runs, takes of anchors, joins, meetings, set-ups of transfers, turns and links open no toss of a list. So they count in $`Q_{\rm run}`$ and add no attempt. A run tests no more tags than in Theorem E. Lemma X2 holds at the leaves of the line, and its event now ends one link. $`\square`$

*Interpreting the bound.* At 17 of 25, beside $`R`$ and under the factor 1.12, the term for guessing the digits is $`2^{-92.6}`$ per start in form (a). In form (b), Lemma M2 (a) of KF puts it at $`2^{-82.6}`$ at $`q = 2^{10}`$ and $`2^{-72.6}`$ at $`q = 2^{20}`$.<sup>[computed](../code/calc/variants/lasting_links_prices.py) before the factor</sup> The terms for long tags, transfers and set-ups come from KF and SM and are smaller at these lines.

## 4. Attacks when rules are dropped

The attacks below were run in a toy model at 3-of-5. The toy model idealises the set-up, the anchor run, the links and the samples. Each link carries a single six-bit digit. The key's place lies below the host's node, and the host is the sole party asked for counters and the sole prover. MN's Table U1, by contrast, assigns a host no leaf of the key. No counters are sent; a verifier instead receives the hint of Lemma X3 of SA (digit times noise plus a dither, uniform on 12 bits). Moreover, the toss of a block fixes the nodes and does nothing else, members prove no score, the caller of an honest party approves every later link, a cheater may change its secret without limit, and the coordinator is given the true value for Check. The plays drop rules concerning version and form, the start of a set-up, anchored sessions, pins, verdicts, restarts, the leaf of the key and the host; most of them produce one of three effects. When any single one of five rules is dropped, no play succeeds, because each of the five is backed by another rule or by the construction. The five are the end of a pool with its end, the single List, the pin of counters, the tag of counters and the names in this tag. The first is played against later links only, and the tag against a changed leaf only, since the toy sends no counter.

- A false statement is accepted, whether an offset, a long sum, a false claim or a false opening. A host's false yes is accepted when a single verifier, rather than $`T - 1`$, is corrupt, or when the host is taken from the call. A late yes is accepted given a second toss, or, if the pool and its calls have no pin, on a link whose secret the host fits after the toss (1 of 1 trials for each, 0 with the rule kept). The toy reduces that fit to a single linear system. In the design a secret has bounded entries, which makes the fit a short-vector search; no experiment here runs such a search.
- An honest link is ended with no fault.
- A value leaks or is revealed: the engine key; a difference of masks, with labels that name no run; in place of rules, a difference of two secret draws under a rule, given a second proof in one block on another attempt (1 of 1, 0 with the rule kept), whereas a second List reveals nothing, as it reads the same seed; a second set of counters; or the noise of a sample, in the hints that Lemma X3 provides but not in counters as sent on the leaf of the key.<sup>[measured on a toy](../code/calc/variants/menu_modules_toy.py)</sup>

Some attacks need less. A set-up, store or key in a form that ought to be refused is accepted. If the pad on step 3 is omitted, the cheaters compute the mask and phases of one honest party plus twice the noise of the anchor under $`\mathsf{G}'`$, while with the rules in place only the total over both honest parties is revealed. In still other cases, a call proceeds after a refusal.

Two attacks require dropping two rules at once. The first removes the pin of counters and the names in their tag. The second removes the form's number in the description together with the same number in cd, yielding a single kid for two forms; removing only one of the two yields two kids, because did hashes the description. If the one rule dropped is that counters are formed once, the noise of a sample is revealed from the hints (toy, 1 of 1). Lemma X3 allows for 31 sets of hints on one sample; between 4 and 12 sets halve the width of the noise, and between $`2^{42}`$ and $`2^{44}`$ sets reduce it to 1/2. Counters in their sent form behave otherwise. With the constants of Table 1 of SA, on the key's 128 places ($`p = P`$), all 1,000 sets on a single link are equal, and the probability that a dither or the noise changes a counter is below $`2^{-75}`$ for a link and list. At $`p = Q`$, which holds on the places of Upload, 2,000 sets distinguish the noise from a decoy in 20 of 20 trials, and a single set does so in 106 of 200.<sup>[measured](../code/calc/variants/menu_modules_counters.py)</sup>

One more attack drops four rules at once: the rule that counters are formed once, the pin of counters, the fresh bytes of each dither and the names in its stream. With all four dropped, two hints determine the noise exactly (toy, 1 of 1, and 0 of 4 with one rule kept). For counters as sent at $`p = P`$, a decoy for the noise changes no counter on 100 pairs of links with equal dithers (32 of 100 at $`p = Q`$). Keeping any one of the four rules defeats the attack on two sets. Neither noise attack, from many sets or from two, succeeds when the single rule kept is the first of the four, because no second set is then formed, or when it is the pin, because every set on the pinned link is then equal.

The experiments read events from true values. They do not count a first guess on each new link, which the rules permit and which passes with probability 1 in 63 in the toy. A pass is counted only at an end that has seen a failed guess. When there is no pin, in sessions or in calls, a step picks up the ends that are ready at that step.

## 5. Limits

- The level has no reserve. As in MN, on ML-DSA-65 it bears one run of key generation and $`2^{44}`$ attempts per party, and either a single cheater or the coordinator can end this run without being identified.
  - After one set-up, the core lies [about 0.4 bit](glaze-menu.md#9-the-join) above a stock key on menus F, G and H, and 0.08 bit above it on menu L, while running key generation a second time costs a bit.
  - Starts of set-ups and joins, including failed ones, eat into this room. At 17 of 25, [the factor of the set-up](glaze-lasting-setup-modules.md#4-lemmas-and-theorem) rises from 0.002 bit after one start to 0.07 at $`2^{10}`$, and in form (b) the anchor adds a further 0.014. With $`2^{10}`$ starts, these factors use up roughly all of menu L's room.
  - In form (b) cheaters can make a store with each honest party separately, giving a key up to $`mR_{\rm s}`$ stores. At 17 of 25 the caller, following [AF](glaze-lasting-anchor.md#5-prices), caps $`R_{\rm s}`$ at 113, which keeps the number of stores below $`2^{10}`$. By Table 4 of SM, with $`2^{10}`$ starts $`\mathsf{MLWE}'_{\rm last}`$ would be only 1.7 bits above ML-DSA-65 in Core.<sup>estimated</sup>
- The caller keeps the count $`q`$, under the premises about counts in section 1, and these counts are never rolled back.
  - By ending links deliberately, a cheater uses up $`q`$ as fast as the caller permits. A relay that drops frames also uses up the counts of two honest parties.
  - With one restart per party per day, a pair's turns exhaust $`q = 2^{10}`$ in 17 months, and its links beside a host's process exhaust it in the same time.
  - A new store does not reset $`q`$, and cd fixes the line. Hence, once $`q`$ is exceeded, Theorem V (b) does not cover the key.
  - When a cap toward a partner is reached, the caller refuses, for the lifetime of the key, every further start counted by that cap, including every set-up with that partner. That splits the pair, and nine such pairs sharing no party leave no set of 17 among 25.
- As in MN, counts are kept on disk and never rolled back for a signer's starts, for set-ups and joins and for runs of key generation, and the same holds for the mark of a stop and the mark that ends a key.
- The cap on starts can run out. Without being identified, a cheater in $`S_0`$ can spoil the store or the anchor. A new anchor run requires tied ends within the set-up's lifetime, and failed starts and refills are counted. Once the cap is reached, the key makes no new store.
- Memory must not be cloned. As in KF, cloning a live process repeats verdicts and draws, and reveals the key; toys of the lasting form carry out this attack ([copies](../code/calc/variants/lasting_copies_toy.py), [links](../code/calc/variants/lasting_links_toy.py)). By [the step on thresholds](glaze-lasting-samples.md#4-lemmas), a snapshot restoring only the ends reveals a pair's digits within 20 lives and roughly 20,000 sessions, the counts of a sweep in [Proposition 4 (b) on lost marks](glaze-lasting-samples-state.md#4-from-lost-marks-to-the-keys).<sup>sketch</sup>
- At most one party can identify the sender of a false proof, and none can if the sender also breaks a tag. The party that sees the false proof ends the link, and the others answer. Once a new link is made the pair signs together again, so a cheater can spoil sessions over and over, within the bound $`q`$.
- A coordinator can call a set only if each of its ordered pairs has a ready link.
  - If both ends of a pair restart and no turn comes between the two restarts, the ends have to run fresh base transfers.
  - A host that runs in a second process of its party needs a second prover's end at each partner. Reading (xi) has a partner keep just one such end, which means a new link of one process ends the other process's pools. So under this reading the caller must keep the host in the one process of its party.
- The limits of MN, SM, AF and KF apply here in the same way. Corruption is static, and queries are classical.

Lemma V1 and Theorem V have no Lean counterpart.

The constructions used here come from MN, SM, AF and KF, with KF passing on those of [lasting transfers](lasting-transfers.md).
