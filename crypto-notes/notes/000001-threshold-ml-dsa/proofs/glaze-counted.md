# Glaze, joined and counted: rules, lemmas, theorem and rows

This file defines joined Glaze on a key on small groups under a count for each signer set, then proves it unforgeable (Theorem B). The theorem covers a dealt key, static corruption of at most $`T - 1`$ parties and a classical random oracle, and it bottoms out in MLWE with continuous errors and SelfTargetMSIS. The file further lays out the rules of the count together with each step's inputs, the lemmas bounding what those rules allow, the parameter rows where the bounds are evaluated, and what becomes visible when a rule is dropped.

Under these rules, the life of a joined Glaze key is bounded. A fixed number $`n_{\rm P}`$ of pools is allotted to each signer set (one on most rows, 64 on the row for tests), and each pool prepares at most $`A`$ attempts. For every set, each party holds a mark on disk, which is written before its secret or its reply leaves. A ledger caps the total charge of a pool's releases, and lanes let at most one block of a lane wait. In the early form the terms over attempts read $`Q_{\rm e} = A\,n_{\rm P}\binom{N}{T}`$ attempts, about $`2^{33}`$ at 17 of 25 ($`2^{34}`$ on rows 181 and 182), in place of $`Q_a \le 2^{72}`$. The late form is different. There the coordinator sees a toss before any mark is written, so the terms that read the toss keep $`Q_a`$.

[The short-life form of Glaze](glaze-sized.md), which is sized for $`2^{44}`$ attempts, and [the lower bound on memory rules](lower-bounds/memory-rules.md) use these results of this file:

- rules C1 to C3, with the steps that carry them (section 2);
- Lemma B1, part (a) of which bounds a set's pools (section 4);
- Lemma B2, where part (b) allows the early form to replace $`Q_a`$ with $`Q_{\rm e}`$ (section 5);
- Lemma B3, which pays for the ripple of the comb over releases only, with the conditions imposed on a row (section 5) and the rows that satisfy them (section 6).

*Words.* The *host* is the machine with one store of [Table D of Glaze's proof](glaze.md#the-deal-the-reservation-and-the-coordinator), with all parties and processes that use this store.

## 1. Setting

Three files meet here. We write J for the file on [the joined form](glaze-joined.md), G for the file on [the key on small groups](glaze-group-keys.md) and N for the file on [a count for each signer set](glaze-set-counts.md). So "Lemma G4" is Lemma 4 of the file on the key, and "Lemma N4" is Lemma 4 of the file on counts.

Lemmas A1 to A12 and Theorem A are those of J, and lemmas with plain numbers are [Glaze's](glaze.md). Lemmas on the centred row keep their names with the word *centred*. Lemmas B1 to B5 are those of this file. Lemmas K, F and R are Glaze's too, and Lemmas D and G′ are those of [key generation in five rounds](glaze-keygen.md).

The model is that of Theorem A, with the duties of N, section 4. Corruption is static, the adversary is classical, and the key is dealt as in G.

Files G and N change Glaze in its *unjoined form*, where links carry MACs, the toss comes after the engine, each signer derives the challenges, and every attempt has one rotation. Joining raises four questions:

- Game 5 of J removes the abort at a foreign score. Is the number of waiting blocks still bounded by the lanes? (Lemma B1)
- Which terms of the bound read the small counts? (Lemmas B2 and B3)
- Do shares modulo $`p'`$ serve? (Lemma B4)
- With one draw for each block, does one noisy copy of the key still answer all releases? (Lemma B5)

The saving lies in the answer to the second question. Under a count, the comb's ripple is paid for across few releases, and in the early form each statistical condition is paid for across few attempts.

## 2. The steps

*Row.* A row has the columns of J and these: a *class* of key, the *form* (early or late), a number $`n_{\rm P}`$ of pools for a set, the most attempts $`A`$ of a pool, a number $`n_{\rm o}`$ of lanes, a bound $`\mathsf{U}`$, and the numbers of centrings and of moves. The class is the format, the widths, $`T`$, $`N`$, $`h`$, $`z_0`$, the modulus, the numbers $`a_d`$, the weights and, in each part of the key, the variances of the copies and a floor. The digest cd in the description hashes all these numbers with the record of the row in J, which holds 6 and 12 on row 172 where J has 5 and 10. Each row has $`T' = T`$, and a list holds one row. So the key serves sets of exactly $`T`$ parties, all of them or a list of them. We call these the *served* sets.

*Key.* It is that of G, section 2, with its rule that the record fixes the form of Load, and with the changes of N, section 1: copies for sets of at most $`z_0`$ parties (3 at 17 of 25, and 2 at 13 of 19 and at 7 of 10), and weights that meet (1′) there. The modulus of the class is $`p' = 2^{20} - 3`$. So the first part of the key lies on a polynomial $`f`$ of degree at most $`T - 1`$ over $`\mathbb{Z}_{p'}`$, values of $`f`$ and their covers are drawn below $`p'`$ by rejection, and the scaled share in a set $`S`$ is $`D\lambda_i^Sf(x_i)`$ modulo $`p'`$. The masks on the images stay modulo $`q`$. There is no $`\mathbf{u}_0`$. The key check is that of J, on the rest and at the row. The variances may differ between the two parts, since all lemmas read one coefficient at a time. Further tests that are fixed before the deal join the check, as there, and the floor on the length of a rest is one of them. A dealer may draw $`f`$ with uniform coefficients beside $`f(0) = \mathbf{s}_1`$, which makes its values on any $`T - 1`$ places uniform. It also draws the lasting key of J for each party, and the body holds it.

*Pool and signing* are the steps 1 to 9 of J, with $`\mathbf{u}_0`$ read as zero. The three rules of N take these places.
- (C1) *Marks.* Birth, name, trace and lock are those of (N1). A party marks a pool once, and ends it if the set has $`n_{\rm P}`$ marks already. In the early form it marks in step 3, before its secret leaves, and in the late form in step 6. The state of a pool holds a *flag*, which is set once the mark is on disk. A party binds no block and opens no pad of a pool with no flag.
- (C2) *Ledger.* In step 9 the party adds the charge of (N2) for the challenge that it kept in step 7 and steered to in step 8. It answers only if each sum is at most $`2^{16}\mathsf{U}`$, and the charge stays. Unlike in N, it may add the charge before the other tests, since each failure spends the block.
- (C3) *Lanes.* Block $`b`$ lies on lane $`b \bmod n_{\rm o}`$ of its pool. In step 6 the party drops each other block of the lane that it has bound and not answered, whether it has scored or proved on it or not.

As in N, the steps of a pool never run concurrently, and a drop is irreversible. A host's duties concerning names are those given in [section 11 of Glaze's specification](../specs/glaze.md#11-what-the-caller-must-ensure), referred to below as section G11. Two of them apply to the steps here. Under the first, whenever a key is taken, and whenever a name under $`g`$ is otherwise written, all processes put an end to the sessions, pools, approvals, loaded records and tested values that a lost name or entry has left behind under $`g`$. This ending is one step of each pool, and it amounts to a drop by the caller. Under the second, an approval of a message is tagged with the name of its deal or run, and step 6 checks that name against the name under which the pool's key was loaded. The rules act on sent bytes, public values and marks, and Lemma A8 (c) accordingly holds with them. A failed write counts as a drop by the caller. It and the ending above stand under the duty on each drop, that it reads public values only, and as in N neither a drop of a key nor this ending runs while Keys is in flight.

**Inputs.** Tables A to C follow [the rule on tables of inputs](../specs/definitions.md). "Section J6" is section 6 of [the specification of J](../specs/glaze-joined.md), and so on. Tests (G) and steps 1 to 14 of a run are those of [key generation](../specs/glaze-keygen.md#4-the-rounds) as G changes them. Commitments, paths and proofs go to all members alike, so their strings name no receiver, and sid names key, set and row through the task. The form has no judge, and no refusal names a party. A refusal ends a run of key generation, a session of a pool or, at Mark, the pool, and it spends a block once Score, Prove or Answer has taken it. A failure in Keys of (G9), (G11), key check, floor or a test on keys is a fault, under the rule and the stop of G, section 2, but no copy serves after it (Table A). Each other refusal changes nothing, and the proof bears each such try, since it reads only sent bytes, public values, marks and ideal parts (Lemma A8 (c)).

**Table A.** The key. All steps of Table A in N stand, but for the taking of a copy. So do the locks of the host there, and in Table B there *start*, *Keys* and the row that picks a name. These rows change them or join them.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| take a description, in each role | list, sets, level | trusted | as in N, where (G0) asks: one row, of section 6; the level 192; sets that rise as integers, lie below $`2^N`$ and have $`T`$ members; cd of the own numbers for this row in the plain form, and in none of [the further forms](../specs/glaze-joined-forms.md) or [the tossed one](../specs/glaze-tossed.md) |
| | version | formed | a byte of its own, which no other file takes; a call under another version is refused |
| | class, row, form, $`n_{\rm P}`$, $`A`$, $`n_{\rm o}`$, $`\mathsf{U}`$ | formed | from the code, by the number of the row; no message, description or store gives one of them |
| deal | coefficients of $`f`$, lasting keys | formed | under the dealer's key of G, each under a label of its own that names the coefficient or the party; coefficients lie below $`p'`$, by rejection; $`f`$ is erased with the rest |
| | verdicts | formed | key check and floor on each rest of each served set; all $`N`$ shares lie on one polynomial of degree $`T - 1`$ or less, with the value $`\mathbf{s}_1`$ at 0, in place of the tests on the sum of shares in J; the tests on keys of section J3; at a failure all is drawn again on 64 fresh bytes, before anything leaves |
| import | body | trusted | as in N; the length that class and list give, with the lasting key; a share below $`p'`$; the tests on keys of section J3 |
| round 3 of a run | none | formed | points and covers below $`p'`$; (G5) with key check and floor on each served set that holds the party |
| round 4 | sent points | tested | (G6): $`\ell`$ polynomials below $`p'`$ from each party whose point is not derived, under agree; their values are free, and the share is formed modulo $`p'`$ |
| start | string | as the base | from the own disk; unlike in N and in the five rounds, the host lets no copy of it serve again, also after a failure of (G9) or (G11) |
| | marks | trusted | as in N; one count for each served set that holds the party; a process with no marks takes no step of a signer in Tables B and C; a process takes one Load that passes for a name, reads the marks once, under the lock and the tag, and counts from this copy until it ends; Keys reads the bytes that passed Load |
| Keys | $`S`$ | picked | approved by the caller; (G10): it rises, lies below $`N`$, holds the party, has $`T`$ members and is served |
| | rest, $`\kappa`$, scaled share, keys | formed | step 14 with key check and floor; $`\lambda_i^S`$ modulo $`p'`$ on the points of $`S`$; the lasting key is that of the body for a deal and the derived one for a run; the tests on keys of section J3; these *tested values* lie in memory, under $`S`$ and the name of (N1) |
| Install | file | free | approved by the caller; section J4, with the centrings and moves of the row; $`\mathbf{t}_0`$ from the record that passed Load; a kept pass is looked up as there |
| drop a key | a word of the caller | trusted | as in N; the record that passed Load and all tested values under its name go too, in each process, and no later Load takes this name |

**Table B.** The pool.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| request | $`g`$, party | picked | a name whose record passed Load in this process, as the approval gives it; the row is that of its description; the refusals of section J6 stand |
| | $`S`$, sn | picked | tested values under this $`S`$ and the name that the approval gives ($`g`$ and the number of the party); the party has installed sn under this key; the process holds the marks under the name of these values, and $`S`$ has under $`n_{\rm P}`$ marks there |
| | number $`B`$ of blocks | tested | $`B \ge 1`$ and $`BK_b \le A`$ |
| | approval of $`g`$, $`S`$ and $`B`$ | trusted | a word of the caller for one party, which it names by number; it serves one start, and with none the request is refused; only progress reads it |
| | count of starts, 64 bytes | trusted | as in sections J6 and J8 |
| | task, layout, form | formed | from $`g`$, $`S`$, $`B`$, sn and the row; the layout of Table 3 in J, and none [on squares](../specs/glaze-squares.md); the task of the coordinator must be equal |
| all rounds of the session | all replies | as the base | [the engine](../specs/moulin-unaided-engine.md), with its tests of form, own entry, echo and toss on each reply, those of steps 3 to 5 and of the final check among them; reference string from $`g`$, channel keys and pads from the pair keys of $`S`$, and sid from the task and the nonces |
| step 2 | none | formed | all draws and the own entry, from the bytes of the start, sid, the coins and the tested values |
| step 3 | lists | as the base | one entry for each member, with $`B`$ nodes; the own entry stands; then, in the early form, Mark |
| Mark | none | formed | the count of the set of this pool, in the marks under the name of its tested values, found from the set alone and from no place in a list, sn or sid; at $`n_{\rm P}`$, or if the write fails, the pool ends; test and write are one act over all pools; flag and reply follow the write |
| step 4 | secrets | tested | each opens the commitment at its place; the toss seed is formed from $`g`$, sn, the own digest after List and the secrets |
| step 5 | links | free | the final check weighs them |
| | ties, proofs on key blocks | tested | one for each other member, for its listed digest, on the own toss seed; the own tie stands; toss 2 opens only after all have passed; ties, nodes, links and the last digest are kept |
| ready | none | formed | at the pass of the final check, once: all blocks fresh and the ledger at zero |
| take a pool | sid | picked | a ready pool of this process that no signer has taken, with the tests of section J7; a party keeps one signer for each pool, and the head differs from those of the pools that stay; with no flag, the set has under $`n_{\rm P}`$ marks under the name of this pool; only then may the party drop all blocks of an earlier pool of this name and set, as one step of that pool |

**Table C.** Signing, and the other roles.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| steps on a block | head: 8 bytes of sid, and $`b`$ | picked | one pool that the party holds, $`b \lt B`$, and the state that the step asks, where section J7 says what a refusal spends; set, tested values, tables, flag, ledger and lanes are those of this pool, and nothing is filed under a head |
| | fresh bytes | trusted | as in section J7 |
| Commit | none | formed | on a fresh block, with no approval and no mark: nonces, cells, pad and its commitment |
| step 6 | approval of $`g`$, $`S`$ and a message | trusted | a word of the caller for the party of the pool, by number, on its key and set, under the name of the deal or run from which the key of the pool was loaded (section G11); the game counts it; $`\mu`$ is formed |
| | $`\mathsf{e}`$ | free | 64 bytes, which step 8 tests; the content is formed from the last digest, the toss seed, $`b`$, $`S`$, $`\mu`$ and $`\mathsf{e}`$ |
| | mark, lane | formed | after all other tests: with no flag, Mark in the late form and a refusal in the early one; then drop, binding and reply in one act |
| step 7 | $`K_b`$ strings $`\tilde{c}`$ | free | $`c`$ is formed; one that is not admissible makes its attempt void |
| step 8 | $`k`$ | picked | below $`K_b`$, and not void |
| | padded sum, path, $`T`$ seeds | tested | each seed is hashed with sid, the party of its place and $`b`$; with leaf and path they give the bound $`\mathsf{e}`$; depth and sides come from $`k`$ and $`K_b`$; the own seed stands |
| | $`T`$ scores | tested | below $`P`$; the own score stands; the sum lies in the window of the row; the others count only beside their proofs in step 9 |
| | pick | formed | steering on the opened sum and $`\mu`$, with the tables of the pool, gives the kept $`\tilde{c}`$ |
| | statement, share of the link, path, proof | formed | from the own block; a witness that misses a range or an equation is refused before the first trial |
| step 9 | $`T`$ shares of the link | tested | the own share stands; they sum to the kept link |
| | $`T - 1`$ proofs with paths | tested | one for each other member, in the order of section J7; the statement is formed from the own content, $`k`$, $`\tilde{c}`$ and record, the listed score and share, and the kept tie; it opens to the kept node at place $`k`$ |
| | charge, label, response | formed | once the step has taken the block; the charge from the kept $`\tilde{c}`$, where add and test are one act; the label from the content, $`k`$, the scores of step 8 and the shares of this step |
| drop a block, end a process | a word of the caller | trusted | the choice reads public values only; an end loses sessions, pools, flags, ledgers, approvals, tables and tested values |
| coordinator | description, record; $`S`$, $`B`$, messages | trusted | as a verifier; from its application; it holds no secret, keeps no mark, and forms task, $`\mu`$, sums, $`\mathsf{e}`$, picks and calls |
| | file, all replies | free | lengths; Combine and the test of the signature as in section J7; it binds a block once it has no more use for the last one of the lane |
| verifier, outsider | public key | as the base | Table A in N; message and signature as in FIPS 204 |

**Counts.** Put $`Q_{\rm e} = A\,n_{\rm P}\binom{N}{T}`$ and $`Q_{\rm r} = n_{\rm P}\binom{N}{T}\lfloor\mathsf{U}/\tau\rfloor`$. Let $`Q`$ be $`Q_{\rm e}`$ in the early form and $`Q_a \le 2^{72}`$ in the late one. The letters $`e_t`$, $`w_t`$, $`N_t`$, $`\mathsf{P}`$, $`X`$ and $`\Pi_0`$ are those of N, where $`t`$ counts the honest signers of a set. To keep it apart, the widening of J is written $`t_{\rm w}`$ here. The number $`\eta`$ of N is written $`\eta_{\rm s}`$. It may be any value with $`\omega^2 \le 1 - \eta_{\rm s}`$, and the budget (2′) reads it.

## 3. The key modulo $`p'`$

Shares, responses and the masks on responses live modulo $`p'`$. Copies, parts and rests are integers or fractions over $`D`$ and are not reduced modulo anything, while images and their masks are still taken modulo $`q`$. The entries of a signing response are under $`p'/2`$, and so, as in J, the coordinator decodes the response from its centred residue. By Lemma B4, Lemmas G2 (a), (c), N1 and N5 hold at this modulus.

## 4. The rules

*Complete* lists and blocks are those of J, and *drop* is that of N. A *release* is an answer of each member of $`H`$ under one label. A complete block *waits* while it has no release, the honest members that answered it did so under one label, and no honest member has dropped it.

**Lemma B1 (the rules; in place of Lemma N3).** From Game 5 on, for each set $`S`$: (a) at most $`n_{\rm P}`$ pools have a complete block, each with at most $`A`$ attempts, and in the early form at most $`n_{\rm P}`$ pools have a complete list or are ready at an honest party; (b) the releases of a pool have $`\sum\lvert c(\zeta)\rvert^2 \le \mathsf{U}`$ at each root, and number at most $`\mathsf{U}/\tau`$; (c) at most one block of a lane waits at any time; (d) a complete block that does not wait has no later release.<sup>proof; in [Lean](../lean/Glaze/Counted/Main.lean#L12 "Glaze.Counted.marks, ledgers, lanes, closes") over an ideal check, on ML-DSA-65</sup>

*Proof.* (a) Fix an honest member of $`S`$. It has bound each complete block, and opened its secret on each complete list, so it has marked the pool. A pool is one session, in which a party opens its secret once. Its flag lies in the state of this session, so each such pool raised the one count of $`S`$ on disk, in the marks that were born with the string of its tested values, and the request passed the test on $`A`$. By Lemma A6 a pool that is ready at an honest party has a complete list. (b) The member has answered each released attempt, on the one ledger of the pool. It charged the challenge that it kept, which is the pick and is admissible, by step 8. In the charge of (N2) the vector $`u = cc^\ast`$ is self-adjoint with $`\lvert u_j\rvert \le \tau \le 60`$, and each entry $`C_i`$ of the table of cosines lies [within 1.67 of its value](glaze-centred.md#2-lemmas) $`2^{48}\cos(\pi i/256)`$. So at($`u`$) misses $`2^{48}\lvert c(\zeta)\rvert^2`$ by under $`254 \cdot 60 \cdot 1.67 \lt 2^{15}`$, and a charge is at least $`2^{16}\lvert c(\zeta)\rvert^2`$. The mean of $`\lvert c(\zeta)\rvert^2`$ over the roots is $`\tau`$.

(c) Let $`B_1 \ne B_2`$ wait on one lane. A block that waits has an honest member that has not answered it. Take such an $`x`$ for $`B_1`$ and $`y`$ for $`B_2`$. Both have bound both blocks. Since $`x`$ has not dropped $`B_1`$, it did not bind $`B_2`$ after $`B_1`$. When it bound $`B_1`$ it had bound $`B_2`$, and it did not drop it, so it had answered it. Hence $`x \ne y`$, and likewise $`y`$ answered $`B_1`$ before it bound $`B_2`$. An answer of $`x`$ on $`B_2`$ follows its proof, and step 8 tested that all seeds give the bound $`\mathsf{e}`$. The block is complete, so the one list behind $`\mathsf{e}`$ holds the commitment of $`y`$ at its place. Another seed under it is an abort of Game 1. The seed of $`y`$ before it left is the abort of Game 5 at an unsent secret, which $`\varepsilon_1`$ prices and which stays to the end. A seed leaves at the binding, so $`y`$ had bound $`B_2`$. So $`x`$ answers $`B_2`$, binds $`B_1`$, $`y`$ answers $`B_1`$, binds $`B_2`$, and then $`x`$ answers $`B_2`$, each before the next, which is a cycle. (d) A member answers a block at most once, by Lemma A8 (a), so two labels leave no release, and a drop is final. $`\square`$

A quartet can fall in two blocks without affecting the rules, because a leaf shows its four shares only under masks.

## 5. Counts, conditions on a row and the theorem

**Lemma B2 (counts).** (a) In both forms there are at most $`Q_{\rm r}`$ releases, and at most $`Q_{\rm e}`$ attempts in complete blocks. (b) In the early form each term of Theorem A and of Corollary A1 that reads $`Q_a`$ holds with $`Q_{\rm e}`$ in its place. The terms that read $`Q_{\rm run}`$ or $`Q_h`$ alone do not change.<sup>proof; (a) in [Lean](../lean/Glaze/Counted/Main.lean#L16 "Glaze.Counted.counts") over an ideal check, on ML-DSA-65</sup>

*Proof.* (a) Sum Lemma B1 (a) and (b) over the sets. (b) Go through the terms. The count $`Q_a`$ of Theorem A can reach $`h_{\max}Q_{\rm e}`$ here, through false lists. We test the ties, the link and the exception of Lemma R only on the toss of a complete list, since no other toss reaches Commit. A pool pays $`Z_b`$ and makes its heavy draws when its list completes. Commit and all later steps run in ready pools only, and they hold the images, pads, scores, trials, proofs, picks and masks. By Lemma B1 (a) all these pools have at most $`Q_{\rm e}`$ attempts. What is left are the steps before a list completes, which marks do not bound. List draws seeds, $`\nu`$ and directions. From Game 1 on an honest leaf is formed when it opens, and a latent is drawn when Commit first reads it, so a pool that is never ready draws no direction. Counts and places of second draws that show at List are independent of the kept values and are drawn apart. Its nodes, ties and proofs on key blocks are priced per hash call, in $`\varepsilon_1`$ and $`\varepsilon_{\rm P}`$. A party that was shown a false list may open its secret and send its links there. This spends its mark, and shows uniform values and a simulated proof, as in J. $`\square`$

The coordinator of the late form sees a toss before any mark is written and chooses which pool it will spend. In this form, $`Z`$ and all events reading the toss keep $`Q_a`$.

**Lemma B3 (the ripple at few releases; in place of the constants of Lemmas 5 (c) and 10 in Lemma A11 (e)).** Let a row have numbers $`\varepsilon \ge 2^{-90}`$ and $`\beta_{\rm r} \le 2^{-10}`$ with $`\varepsilon_{[2]} \le \varepsilon \le \beta_{\rm r}/200`$, and let the density of Lemma 5 (c) be at most 2.8 on the comb of 128 and 7.5 on the comb of 64. Let $`\mathcal{B}`$ be the event that the ripple at the nonce of $`i^\ast`$, the least member of $`H`$, passes $`\beta_{\rm r}`$. Put $`p_{\mathcal{B}} = \min_s(\varepsilon_{[s]}/\beta_{\rm r})^s`$, over the $`s \ge 2`$ at which Lemma W2 (c) gives $`\varepsilon_{[s]}`$. Then Lemma 10 holds with

```math
\Lambda_{\rm r} = Q_{\rm r}\Big(p_{\mathcal{B}} + (1 + 1.01\beta_{\rm r})^{\alpha'}\big(0.501\,\alpha'\varepsilon^2 + \varpi\,h_{\max}2^{-77}\big)\Big),
```

where $`\varpi`$ is 3 on the comb of 128 and 8 on the comb of 64. The abort at $`\mathcal{B}`$ in Game 7 costs at most $`Q_{\rm e}\,p_{\mathcal{B}}(1 + 2^{-60})`$, in both forms.<sup>proof; in [Lean](../lean/Glaze/Counted/Main.lean#L23 "Glaze.Counted.rippled") the factor of one release on rows 171 to 178</sup>

*Proof.* Follow the paragraphs on Lemmas 5 (c) and 10 in the proof of [Theorem W](glaze-shaped.md#theorem). Off $`\mathcal{B}`$ the ratio $`(1 + e)/(1 + e')`$ lies within $`(\beta_{\rm r} + \varepsilon)/(1 - \varepsilon)`$ of 1, and with the factor $`e_{\rm s}^{2h}`$ within $`1.01\beta_{\rm r}`$. The mean of $`\tilde\Xi`$ is at most $`1 + p_{\mathcal{B}}`$, by Markov's inequality on Lemma W2 (c), and its mean square distance from 1 at most $`1.001\varepsilon^2`$. The bound on $`\tilde\tau`$ takes the density times 1.05 and the factor $`1/(1 - 1.01\beta_{\rm r}) \lt 1.001`$. Taylor's theorem gives one factor for each release, and Hölder's inequality runs over releases only. Read $`\mathcal{B}`$ at the challenge that $`i^\ast`$ keeps in step 7. This party binds blocks in at most $`n_{\rm P}`$ pools of a set, since it marks each, so there are at most $`Q_{\rm e}`$ such attempts. From Game 6 on its latent is drawn at Reveal, after the mark, and has its distribution for each rotation and shift. The view before its score reads the latent through the image only, by Lemma A8 (e). So each such attempt lies in $`\mathcal{B}`$ with chance at most $`p_{\mathcal{B}}(1 + 2^{-60})`$, whoever binds later, and a release is one of them. $`\square`$

Each row has one more figure. The number $`\varepsilon_{\rm f}`$ bounds a failed honest proof, in place of $`2^{-165}`$ in Lemma A2 (c), whose proof reads the slack as a letter.

A row of section 6 meets these conditions, which that section checks.
- *Those of J, section 8:* $`b \le 45{,}200`$ and $`N_1`$ as there; $`m_0 \ge 4`$ and $`s_{\max} \lt 2^{32}`$; products in the score under $`0.11P`$; (R4) and (R5) of the centred rows; $`Q(Z - 1) \le 0.32`$ in the early form and 0.30 in the late one, in place of 0.28; tails and roundings under $`2^{-190}`$ in sum; ratios of heavy draws under $`2^{12.4}`$ at a shift of $`2\vartheta \le B/5`$, so $`T \le 17`$; the sum that keeps $`\delta`$ convex under 1; the terms $`K \lt -40`$ under $`2^{-240}`$; in the key check a scale under $`2^{20.5}`$, words from step 2 on under $`2^{123}`$, numerators of step 1 under $`2^{125.1}`$, entries under $`2^{21}`$ and the error of a target under $`2^{-23}`$; $`\omega^2 \lt 0.096`$ and $`\omega^2 \le 1 - \eta_{\rm s}`$; $`\eta_1`$, $`\eta_2`$ and the prices of $`\mathbf{n}_0`$ and of an attempt, as $`\Lambda'_{\rm s}`$ reads them; the caps of the engine at $`A`$ attempts.
- *Those of N, section 4, on the key:* (1′) with integers $`a_d`$; (2′) at $`\eta_{\rm s}`$, in each part; $`D \le 2{,}520`$; each $`V_k`$ over four squared steps; a first width of 1 or more; exact draws that cost under $`2^{-73.9}`$, as Glaze's Table 9 asks; weighted sums under $`2^{63}`$.
- *Those of Lemma B3.*

**Lemma B4 (the key modulo $`p'`$; in place of Lemma K and of the last claim of Lemma A10).** Lemmas G2 (a), (c), N1 and N5 hold for the key of section 2, with $`p'`$ for $`q`$ in the claim on weighted shares, which N1 keeps from G2 (b). The last honest answer on an attempt shows a function of $`\bar{\mathbf{z}} = c\mathbf{s}^\ast + \sum_H\bar{\mathbf{y}}_i`$ and of known values. Under $`\mathcal{Q}`$ a release has the weight $`\varphi_{t\Sigma}(\bar{\mathbf{z}} + c\mathbf{k} - e_tc\mathbf{s}^\ast)`$ on its coset, for a known $`\mathbf{k}`$, within $`e_{\rm s}^t`$.<sup>proof</sup>

*Proof.* Copies, parts and rests do not read the modulus. The proof of Lemma G2 (b) on shares uses a field in which the points $`0, 1, \dots, N`$ differ, and $`D`$ is prime to $`p'`$. So the weighted shares of $`H`$ sum to $`\mathbf{s}^\ast_1`$ plus a known vector modulo $`p'`$. Masks are uniform modulo $`p'`$, so Rime's Lemma 5 leaves the sum of the honest answers, which is the first part of $`\bar{\mathbf{z}}`$ plus a known vector modulo $`p'`$. With one honest signer nothing is masked, and its weighted share is this sum. No lemma asks a share to be short. In the widened form $`\mathcal{Q}`$ is still the weight $`\varphi_\Sigma(\bar{\mathbf{y}}_i + c\mathbf{x}^{(i)})`$, by Lemma A11 (a), so the proof of Lemma N1 stands. $`\square`$

**Lemma B5 (slots; in place of Lemma A12 (c) and (d)).** Lemma N4 holds for the second half of Game 8 of J: its signing has a form that reads $`\mathbf{s}^\ast`$ only through $`\mathbf{V}`$ and $`\mathbf{t}^\ast`$, the first half has at most $`\prod e_{\rm s}^{t + 2}`$ times its mass, over all attempts, and the bound of Lemma A12 (d) on loops and heavy draws holds with $`Q`$ for $`Q_a`$.<sup>proof, as changes to that of Lemma N4</sup>

*Proof.* Picks, strings and all $`v_{H,k}`$ of a block are drawn when the list completes, by the second half of J. This draw reads no key and no slot, and by Lemma A12 (c) it gives them at least the mass of the first half. The shared rotation enters here and nowhere below. A block completes in the step in which its last honest pad opens, and its images and values are set in this step. If it waits, Open and Arm run there as written, for each attempt whose pick is not void. Four points of the proof need a word.

*The steps are defined.* The matrix $`\Sigma`$ is that of $`\mathcal{Q}`$, so $`\Sigma \succeq \Sigma_0 \succeq \sigma^2`$ in each part, and $`\Sigma - \mathbf{D} \succeq \omega^2\Sigma_0`$, where the centred Lemma N4 gives smoothing. Lemma B1 bounds what one set adds, so the abort at Open never occurs. *One loop* has 1,024 values (4,096 on row 172) in place of 64 and the pick of Lemma A9. A round stops with a chance within $`e_{\rm s}`$ of one value, whatever the slot holds. *Sent challenges.* A score on another string than the pick shows a value whose distribution reads no key, by Lemma A8 (e), and the party stops at the call. So a release is on the pick of an armed attempt, and the coordinator's choices are events on the path. *One release.* A block has one release at most, and none after its slot closes, by Lemmas A8 (a) and B1 (d). Whether a block is complete, and whether it waits, follows from the log, sent bytes, marks, drops, the coins of trials and the caps on work, as in Lemma A8 (c). An attempt whose place has no sum in the log is not armed, takes a uniform image and never releases. Blocks that never complete take uniform images, and a block that completes and does not wait runs the loop with uniform images, as in N. The account then runs as written. $`\square`$

**Theorem B.** Take a row of section 6 with its class, a dealt key as in G, the steps of Tables A to C, and the model of Theorem A with the duties of N, with Keys added as in Lemma G′ (g) and [the rule on <i>g</i> for dealt keys](second-committees.md#glaze), as in Theorem G5 (b). A signer forms $`\mu`$ itself. The seal, the link, the signature on a half and the keyed tags are ideal, as in N, and the bound holds no term for them. In the exact model, with exact draws of $`\mathsf{y}`$ and of the coin of a trial, for every order $`2 \le \alpha' \le 2^{14}`$,

```math
\begin{aligned}
\Pr[\text{win}] &\le \varepsilon_{\rm once} + \mathsf{Adv}_{\rm MPC} + R\,\big(\varepsilon_{\rm run} + \eta\,\varepsilon_{\rm pre} + \eta\,\varepsilon_{\rm z} + \eta\,e^{\Lambda_{\rm z}}\varepsilon_{\rm core}\big), \\
\varepsilon_{\rm core} &= \varepsilon_{\rm mid} + Z^{Q}e_{\rm s}^{(2T + 2)Q}e^{\Lambda_{\rm r} + \Lambda_{\rm emb}}(1 + 2^{-14})\big(\mathsf{Adv}_{\rm cont} + \mathsf{Adv}_{\rm ST} + \varepsilon_{\rm post}\big)^{1 - 1/\alpha'}, \\
\varepsilon_{\rm pre} &= \varepsilon_A + \varepsilon_1 + \varepsilon_{\rm P} + Q\big(P^{-4}(1 + T/K_b) + T2^{-169.9}\big), \\
\varepsilon_{\rm mid} &= (h_{\max} + 1)\varepsilon_2 + Q\big(h_{\max}\varepsilon_{\rm f} + 2^{-190}\big) + Q_{\rm e}\,p_{\mathcal{B}}(1 + 2^{-60}).
\end{aligned}
```

Here $`\varepsilon_{\rm run} = Q_h2^{-246}`$; $`\Lambda_{\rm r}`$ comes from Lemma B3; $`\Lambda_{\rm emb}`$ and $`\mathsf{Adv}_{\rm cont}`$ come from Lemma G3; and $`\varepsilon_2`$, $`\varepsilon_{\rm z}`$, $`\Lambda_{\rm z}`$, $`\varepsilon_{\rm post}`$ and the work of the reductions are as in Theorem A at $`Q`$. Corollary A1 applies at $`Q`$. Row 172 steers more widely, and its constants appear in section 6.<sup>proof, by edits to the proofs of Theorems A, G5 (b) and N6; constants [computed](../code/calc/variants/glaze_counted_rows.py), the ripple on a grid; Lemma A9 (d) plugs in a [measured](../code/calc/variants/glaze_z.py) share</sup>

These games change against Table 4 of J.
- *Game 2.* $`\mathbf{y}`$, all other copies and the values of $`f`$ on $`U^\ast`$ are handed out, as in Theorem G5 (b) (Lemmas G2 and B4).
- *Game 5.* Ties, link and Lemma R are tested on complete lists only (Lemma B2).
- *Before Game 6.* Keys forms a rest again and its check is skipped, since check and floor are integer programs that repeat the first verdict (Lemma G′ (g)).
- *Game 6.* Weighted shares lie modulo $`p'`$ under the masks (Lemma B4).
- *Game 7* reads the figures of the row, with $`\mathcal{B}`$ at $`\beta_{\rm r}`$ (Lemmas B2 and B3).
- *Game 8.* The first half is that of J, at $`Q`$ and $`Q_{\rm r}`$, and the second half has slots (Lemmas A11, A12, B1 to B3 and B5).
- *Game 9* has continuous errors, one more copy $`\mathbf{V}`$ and no step on a grid (Lemmas G3 and N5).

*Proof.* The steps of J read the deal at four places: the public key, the pair keys, the share, and a rest with the $`\kappa`$ that passed. The list of changes after the proof of Theorem G5 says what stands there for this key. The write of Lemma F reads $`\sigma_\ast \ge \rho`$, which (2′) gives, and a first width of 1 or more. The centred Lemmas N3, N4 and N6 stand as in J, with section 6 here for section 8 there, and $`\Lambda'_{\rm s}`$ is read on the row. Games 1 to 7 and the first half of Game 8 read a rest through the key check only. So Lemmas A1 to A9, A11 and A12 (a), (b) stand, and so does Lemma A10 but for its last claim, which Lemma B4 replaces. A refusal under the three rules reads public values and marks, which follow from earlier requests. The first half draws the nonces of a release from $`\mathcal{Q}`$ on the true rests, so Lemma 10 holds with Lemma B3, whatever $`e_t`$ is. Lemma B5 passes to the second half at the factor of Lemma A12 (c). At the means 0.32 and 0.30, 32 heavy draws or more occur with chance under $`2^{-166.3}`$ and $`2^{-169}`$. Together with $`4Q2^{-240}`$ for the parts that are left out, this stays under the $`2^{-165.5}`$ of Lemma A12 (d). The steps of the slots are defined for each $`\mathbf{A}`$, and the aborts that Lemma B1 reads stay to the end. After Game 8 the hidden draws are read through $`\mathbf{y}`$, $`\mathbf{V}`$ and $`\mathbf{t}^\ast`$ only, and Lemma N5 applies under (2′). The solver for ST makes these draws itself. Real draws count as in N. Lemma B2 gives the counts.

*Free fields.* Any file is safe, by Lemma A9 and the centred Lemma N3. The game gives approvals of pools, drops and the choice of sets, blocks and attempts to the adversary, and Lemma B1 holds for all of them. Links pass the final check only if they are true (Lemma A7 (a)). The digest $`\mathsf{e}`$ is fixed before a pad opens, and Lemma A8 (b) reads it from the log. Sent challenges are those of Lemma A8 (e). A listed score counts only with the proof of its member, or as the own one (Lemma A10). Two pools can be given one head at a cost of $`2^{32}`$ hash calls, and this only picks the pool on whose state a step runs. The digest of a reservation is stored and signed, and its second time is stored, as in N. $`\square`$

**Corollary B1 (key generation).** Let the five rounds of G, section 2, make the key, with $`p'`$ as the modulus of the class, the row of this file in the description and this key check in round 3. Then Theorem B holds with the changes of Theorem G5 (a): $`R \le R_0`$, and $`\varepsilon'_{\rm gen}`$ added. $`Q_h`$ and $`Q_{\rm run}`$ count under all keys, and $`Q`$, $`Q_{\rm e}`$ and $`Q_{\rm r}`$ under one. Marks are born in step 13. The lasting key is derived, which adds $`R\,Q_h2^{-255}`$, as in Corollary A2.<sup>sketch, on Corollary A2 (b)</sup>

*Sketch.* Change $`q`$ to $`p'`$ for points, covers and shares in steps 7, 9 and 10, in (G6), in the store, in the range tests of Load and in Keys, and interpret the share modulo $`p'`$ in Lemma D (d). The size $`z`$ in Sum($`i`$, $`j`$) ranges from 2 to $`z_0`$. Sent points are free; Lemma G4 (d) reads them off the replies. Lemma G4 makes no use of weights or budget beyond (G5). Points and covers in its step 6 are uniform below $`p'`$, and over $`\mathbb{Z}_{p'}`$ the map between values of $`f_l`$ is one to one. Images and their masks are left modulo $`q`$. The proof of Corollary A2 itemises what the steps of J use from five rounds.

## 6. The rows

Keys have the widths $`(7.2, 1.475)`$ on ML-DSA-65 and $`(1.0, 0.663)`$ on ML-DSA-87, and $`D`$ is 2,520, 420 or 12. All rows have cells of 11 bits, $`W = 3.5`$, two lanes, $`\eta_{\rm s} = 0.9`$ and $`\beta_{\rm r} = 2^{-18}`$. The number $`\varepsilon`$ is the row's $`\varepsilon_{[2]}`$, which lies under $`2^{-25.7}`$ on each row.

| row | format; $`T`$ of $`N`$; $`h`$; form | $`\alpha_z`$, first part | second part | $`a_d`$ | $`2^{24}\gamma_{z,j}`$, $`j \ge 2`$ | $`n_{\rm P}`$; $`A`$ | $`\mathsf{U}`$ | copies + releases, by part | variance of a rest | $`\log_2 Q_{\rm e}`$; $`Q_{\rm r}`$ |
|-|-|-|-|-|-|-|-|-|-|-|
| 171 | 65; 17 of 25; 3; early | 52.76, 131.4, 226.4 | 50.76, 126.4, 217.9 | 282, 29, 18 | 66,813; 11,148; 12,269 | 1; 8,190 | 22,900 | 0.8156 + 0.1838; 0.8476 + 0.1517 | 0.895; 0.862 | 33.04; 28.91 |
| 172 | 65; 17 of 25; 3; early | 52.73, 132.9, 228.1 | 49.99, 126, 216.3 | 283, 29, 18 | 66,098; 11,250; 12,382 | 1; 8,184 | 24,000 | 0.8098 + 0.1896; 0.8541 + 0.1453 | 0.904; 0.857 | 33.04; 28.98 |
| 173 | 65; 17 of 25; 3; late | 82.51, 69.95, 643.6 | 78.23, 66.32, 610.2 | 251, 53, 6 | 119,302; 3,652; 4,020 | 1; 8,184 | 9,700 | 0.7542 + 0.2453; 0.7955 + 0.2040 | 0.740; 0.701 | 33.04; 27.67 |
| 174 | 65; 17 of 25; 2; early | 56.39, 110.7, 969.8 | 53.21, 104.5, 915 | 267, 40, 13 | 90,632 | 1; 8,190 | 19,400 | 0.7447 + 0.2548; 0.7891 + 0.2102 | 1.036; 0.978 | 33.04; 28.67 |
| 175 | 65; 17 of 25; 2; late | 141.9, 60.67, 11,260 | 133.3, 56.98, 10,570 | 234, 65, 1 | 148,072 | 1; 8,184 | 9,100 | 0.6792 + 0.3203; 0.7232 + 0.2763 | 0.752; 0.707 | 33.04; 27.58 |
| 176 | 65; 13 of 19; 2; early | 50.16, 34.22 | 47.19, 32.19 | 54, 16 | 213,969 | 1; 16,380 | 107,600 | 0.7532 + 0.2462; 0.8007 + 0.1988 | 0.734; 0.690 | 28.73; 25.83 |
| 177 | 65; 13 of 19; 2; late | 15.4, 119 | 13.62, 105.3 | 73, 4 | 59,170 | 1; 8,184 | 28,400 | 0.6310 + 0.3683; 0.7134 + 0.2859 | 0.498; 0.441 | 27.73; 23.91 |
| 178 | 65; 7 of 10; 2; early | 26.37, 18.97 | 21.35, 15.36 | 3, 1 | 641,147 | 64; 16,383 | 183,400 | 0.4680 + 0.5316; 0.5780 + 0.4215 | 1.490; 1.207 | 26.91; 24.78 |
| 181 | 87; 17 of 25; 3; early | 41.58, 141.7, 168.4 | 51.43, 175.3, 208.3 | 290, 23, 21 | 53,332; 13,073; 14,388 | 1; 16,384 | 172,000 | 0.9694 + 0.0300; 0.7837 + 0.2157 | 0.802; 0.992 | 34.04; 31.53 |
| 182 | 87; 17 of 25; 3; late | 45.12, 102.1, 198.9 | 53.85, 121.8, 237.4 | 280, 31, 17 | 71,677; 10,453; 11,505 | 1; 16,380 | 110,300 | 0.9744 + 0.0248; 0.8166 + 0.1828 | 0.735; 0.877 | 34.04; 30.89 |
| 183 | 87; 17 of 25; 2; early | 45.07, 80.4, 801 | 59.36, 105.9, 1,055 | 265, 42, 12 | 95,026 | 1; 8,192 | 88,100 | 0.9621 + 0.0374; 0.7305 + 0.2690 | 0.778; 1.024 | 33.04; 30.56 |
| 184 | 87; 17 of 25; 2; late | 81.02, 47.95, 2,778 | 120.2, 71.12, 4,120 | 239, 61, 3 | 138,370 | 1; 8,190 | 56,500 | 0.9526 + 0.0469; 0.6423 + 0.3572 | 0.579; 0.859 | 33.04; 29.92 |
| 185 | 87; 13 of 19; 2; early | 27.64, 29.33 | 34.45, 36.57 | 57, 14 | 182,864 | 1; 16,384 | 337,500 | 0.9694 + 0.0301; 0.7776 + 0.2219 | 0.523; 0.652 | 28.73; 27.19 |
| 186 | 87; 13 of 19; 2; late | 17.1, 37.46 | 22.46, 49.2 | 63, 10 | 129,950 | 1; 16,384 | 180,000 | 0.9701 + 0.0292; 0.7387 + 0.2607 | 0.434; 0.570 | 28.73; 26.28 |

**Table 1.** The keys. The weights for $`j \ge 2`$ stand as $`\gamma_{2,2}`$; $`\gamma_{3,2}`$; $`\gamma_{3,3}`$. The ninth column gives the two terms of (2′) times $`\rho^2`$, and the tenth is in units of $`\rho^2`$, by part.<sup>[computed](../code/calc/variants/glaze_counted_rows.py)</sup> There are 129 inner copies on triples, and 297, 28 or 10 on pairs. Their exact draws cost $`2^{-74.2}`$ at most, $`\Lambda_{\rm emb} \lt 2^{-91}`$, and a weighted sum stays under $`2^{52}`$. On row 171 $`t\,p(t)`$ runs 0.40, 0.68, 0.86, 0.96, 1.00, 1.01, 0.99, 0.99, 1.01. The floor on the length of a rest is the test of section J3, with $`v`$ the tenth column in thousandths, by part. Row 178 is a small row for tests.

| row | deviations: first; second; centred row | $`B`$ | $`m_1`$ | $`s_{\max}/10^6`$ | comb; $`D_0`$ | $`\Lambda`$ | $`n`$ | $`K_b`$ | bar | $`m_0`$; $`b`$ |
|-|-|-|-|-|-|-|-|-|-|-|
| 171 | 120,000; 27,500; 55,000 | 0.10174 | 120 | 1,469 | 64; 0 | 2.519 | 13 | 13 | 976 | 41; 45,046 |
| 172 | 120,000; 28,500; 55,000 | 0.10049 | 120 | 1,452 | 64; 0 | 2.488 | 13 | 12 | 974 | 41; 44,493 |
| 173 | 125,000; 28,500; 55,000 | 0.08851 | 186 | 1,518 | 64; 0.0197 | 3.418 | 16 | 31 | 946 | 36; 44,631 |
| 174 | 120,000; 27,500; 55,000 | 0.10899 | 133 | 1,564 | 64; 0 | 2.706 | 13 | 15 | 976 | 44; 44,966 |
| 175 | 125,000; 28,000; 55,000 | 0.08976 | 191 | 1,537 | 64; 0 | 3.466 | 16 | 33 | 958 | 37; 44,038 |
| 176 | 112,500; 26,000; 55,000 | 0.08408 | 107 | 1,216 | 64; 0.0198 | 1.669 | 11 | 5 | 1,002 | 34; 44,892 |
| 177 | 112,500; 26,500; 40,000 | 0.06934 | 169 | 1,231 | 64; 0.0198 | 2.339 | 13 | 11 | 1,000 | 28; 44,955 |
| 178 | 110,000; 25,500; 50,000 | 0.08544 | 149 | 1,223 | 64; 0.0198 | 1.182 | 9 | 3 | 1,006 | 35; 44,314 |
| 181 | 95,000; 24,000; 45,000 | 0.05521 | 63 | 888 | 64; 0.0198 | 1.393 | 10 | 4 | 1,008 | 23; 43,575 |
| 182 | 102,500; 25,500; 40,000 | 0.04736 | 99 | 922 | 128; 0.0122 | 1.836 | 11 | 6 | 990 | 20; 42,987 |
| 183 | 95,000; 24,000; 45,000 | 0.05588 | 66 | 892 | 64; 0.0198 | 1.385 | 10 | 4 | 1,008 | 23; 44,104 |
| 184 | 100,000; 24,500; 45,000 | 0.04819 | 99 | 932 | 128; 0.0122 | 1.869 | 11 | 7 | 1,004 | 20; 43,740 |
| 185 | 92,500; 23,000; 45,000 | 0.04237 | 49 | 726 | 64; 0.0198 | 0.836 | 8 | 2 | 1,014 | 18; 42,730 |
| 186 | 95,000; 21,500; 70,000 | 0.03901 | 95 | 815 | 128; 0.0122 | 1.318 | 10 | 4 | 1,016 | 16; 44,260 |

**Table 2.** The columns of J. $`B`$ lies within 1% of the least value at which the union bound on a failed key, over all sets, is 1.5%.<sup>[estimated](../code/calc/variants/glaze_counted_rows.py), by importance sampling on the check</sup> Row 172 takes 64 centrings and twelve moves, and all others 32 and ten.

| row | margin, nat | $`Q(Z - 1)`$ | $`\varepsilon_{\rm f}`$ | $`\omega^2`$ | $`\varepsilon_{[2]}`$; $`p_{\mathcal{B}}`$ | $`\Lambda_{\rm r}`$ | ratios for $`f_1, f_2`$; $`f_3`$ | $`\eta_1`$; $`\eta_2`$; $`\mathbf{n}_0`$ | $`\Lambda'_{\rm s}`$ | loss, bits | a key fails |
|-|-|-|-|-|-|-|-|-|-|-|-|
| 171 | 0.00252 | 0.317 | −126.3 | 0.05286 | −34.7; −2,593 | 0.001 | 6.4; 4.4 | −66.5; −45.0; −82.9 | 0.001 | 0.481 | 0.015 |
| 172 | 0.00249 | 0.318 | −126.2 | 0.05286 | −33.9; −2,459 | 0.001 | 6.4; 4.3 | −66.5; −45.0; −83.0 | 0.001 | 0.483 | 0.015 |
| 173 | 0.00260 | 0.300 | −165.2 | 0.04872 | −25.8; −495 | 0.001 | 6.8; 5.8 | −66.6; −45.0; −83.5 | 0.021 | 0.487 | 0.015 |
| 174 | 0.00268 | 0.319 | −126.2 | 0.05286 | −38.8; −3,202 | 0.001 | 6.4; 4.7 | −66.4; −45.0; −82.9 | 0.001 | 0.484 | 0.015 |
| 175 | 0.00263 | 0.298 | −165.2 | 0.04872 | −26.1; −517 | 0.001 | 6.9; 5.9 | −66.5; −45.0; −83.4 | 0.021 | 0.484 | 0.015 |
| 176 | 0.00209 | 0.315 | −122.0 | 0.04600 | −25.9; −944 | 0.001 | 5.6; 3.0 | −66.7; −45.6; −81.9 | 0.001 | 0.478 | 0.015 |
| 177 | 0.00210 | 0.292 | −165.2 | 0.04600 | −25.7; −239 | 0.001 | 6.1; 4.1 | −66.9; −45.6; −82.1 | 0.017 | 0.468 | 0.015 |
| 178 | 0.00210 | 0.317 | −120.0 | 0.02590 | −25.7; −294 | 0.001 | 4.1; 2.3 | −66.6; −44.9; −81.6 | 0.001 | 0.482 | 0.015 |
| 181 | 0.00152 | 0.316 | −127.4 | 0.05337 | −25.8; −1,029 | 0.008 | 6.4; 2.6 | −67.3; −45.7; −81.6 | 0.001 | 0.491 | 0.014 |
| 182 | 0.00157 | 0.300 | −165.3 | 0.04584 | −25.9; −409 | 0.005 | 6.8; 3.3 | −67.5; −45.6; −82.8 | 0.022 | 0.493 | 0.013 |
| 183 | 0.00153 | 0.316 | −126.4 | 0.05337 | −25.8; −990 | 0.004 | 6.4; 2.6 | −67.3; −45.7; −81.6 | 0.001 | 0.485 | 0.015 |
| 184 | 0.00159 | 0.286 | −165.1 | 0.04817 | −25.9; −459 | 0.003 | 6.8; 3.3 | −67.4; −45.7; −82.4 | 0.021 | 0.470 | 0.014 |
| 185 | 0.00124 | 0.316 | −121.9 | 0.04305 | −25.8; −1,142 | 0.001 | 5.5; 1.7 | −67.7; −45.9; −83.2 | 0.001 | 0.481 | 0.015 |
| 186 | 0.00139 | 0.292 | −165.1 | 0.04215 | −25.8; −269 | 0.001 | 6.1; 2.5 | −67.7; −45.8; −82.7 | 0.017 | 0.470 | 0.014 |

**Table 3.** The conditions, row by row. Exponents are base 2. All figures but the margin, $`\omega^2`$ and the last column are rounded up, and $`\Lambda_{\rm r}`$ is read at the order $`2^{14}`$.<sup>[computed](../code/calc/variants/glaze_counted_rows.py); the last column estimated</sup> The loss counts all factors and powers beside $`\log_2R`$, at an advantage of $`2^{-192}`$.

On all rows the tails lie under $`2^{-369}`$, the roundings pass $`\vartheta`$ with chance under $`2^{-200}`$, and the terms $`K \lt -40`$ have mass under $`2^{-2500}`$. The density is at most 2.4 on the comb of 128 and 6.1 on the comb of 64, the sum that keeps $`\delta`$ convex is under $`2^{-39}`$, and the products in the score stay under $`0.08P`$. At the prices of Glaze's Table 9 an attempt costs at most $`2^{-80.7}`$ for each honest signer. In the key check the scale stays under $`2^{20.2}`$, each word from step 2 on under $`2^{123}`$, an entry of a rest under $`2^{20.2}`$ and the error of a target at most $`2^{-25}`$. A pool has at most 44 ciphertexts and 47 pairs.<sup>[computed](../code/calc/variants/glaze_counted_rows.py)</sup> On entries under $`2^{21}`$, each numerator of step 1 of the key check lies under $`7 \cdot 256 \cdot 2^{42} \cdot 2^{64} \cdot 12 \cdot 17 \lt 2^{124.5}`$, since a sum runs over at most seven polynomials and a denominator is at most $`12T`$.

*Wider steering on row 172.* Lemma A9 holds with 4,096 values. A given string is an input with chance under $`e_{\rm s}2^{-4900}`$, from $`2^{15}(512k + 1)^{12}(129/2048)^{256(k - 1)}`$. The bounds in (d) are $`2^{-5.74}`$ and $`2^{12}`$, $`2^{25}`$ rounds fail with chance under $`2^{-221}`$ (with no sample, $`2^{28}`$ rounds under $`2^{-369}`$), a sent string equals the pick with chance under $`2^{-371}`$, Lemma A8 (d) and $`\varepsilon_2`$ read 4,096 inputs, the test of a file takes about $`2^{23}`$ queries, and the solver for ST makes at most $`Q_h + 2^{38}Q`$ queries.<sup>[computed](../code/calc/variants/glaze_counted_rows.py)</sup>

*Reading the bound.* Not counting $`\log_2R`$, the loss in Theorem B stays below 0.5 bit, and the key check costs $`R`$ less than 0.03 bit. The terms over attempts have a sum below $`2^{-89.8}`$. On row 171, $`Q(Z - 1)`$ evaluated at $`2^{72}`$ attempts would exceed $`10^{11}`$, which is why the early rows depend on the marks. The proofs stand as in J, and $`\varepsilon_{\rm P}`$ is that of Lemma A3. The instances are taken from [G](glaze-group-keys.md#4-the-theorem): MLWE with continuous errors in the shape of the format, at this section's widths, and SelfTargetMSIS. Their prices appear in G and in [the page on margins](../security/margins.md).<sup>estimated</sup>

## 7. What dropped rules give away, and what a caller must keep

Table 4 confronts the claims of Lemmas A8 and B1 with adversarial moves, each played out as messages on [a toy](../code/calc/variants/glaze_counted_toy.py). The links, the seal, signatures, the engine's coins, the proofs of scores and the proofs on key blocks are ideal in the toy. Its key check is a coin that fails in one toss out of 32, heads are a byte long, and responses are linear forms in one coefficient. There are no wipes, times or threads in the toy. Full-size parameters are used both for the move on weights modulo $`p'`$ and for [the honest runs](../code/calc/variants/glaze_counted_toy.py) at 4 of 7, which have real keys, nonces and responses: an off-the-shelf ML-DSA-65 verifier accepts all 21 calls in four pools, and another 8 following a restart. Over 150 random walks, spanning 846 ready pools and 754 releases, all claims hold.<sup>[measured](../code/calc/variants/glaze_counted_toy.py)</sup> In the table, the *key shows* when the view goes beyond whole releases: from such a view [two values give the key](glaze-group-keys.md#7-rules-limits-and-open-steps). In sets that are one member short, from two responses at the denominators 23 and 19 come 4 coefficients modulo $`p'`$. When nonces are rounded normals drawn independently of the key and all calls get an answer, sets one member short expose the whole first part after 6 calls on four sets on row 171 and after 5 calls on three sets on row 181. Sets naming a cheater twice expose it after the same number of calls; the tested values of another set do so after at most 10 calls on either row, and one label shared by all calls after at most 40 on row 171 and 14 on row 181.<sup>[measured](../code/calc/variants/glaze_counted_fractions.py)</sup>

| Rule dropped | What showed or passed |
|-|-|
| numbers from the code; marks filed by the set, not by sn; the flag in the pool, not under the head | a second pool |
| one row, with the comparison of classes ([L2](../specs/glaze-centred.md#3-the-list-the-key-check-and-the-nonce)) | a ledger over $`\mathsf{U}`$, or two tosses under an early key |
| a rising list, with marks not filed by place | a second pool |
| all rests checked at the deal; Keys on listed sets only | a verdict on a rest showed at Keys, in 5 and 4 of 6 plays |
| a signed half; the identity key from the description | the network read an entry, and $`T`$ shares gave the key |
| the dealer in the signed string; the digest in it | the true entry opened for nobody |
| the link of the dealer; no older digest; this test with a listed dealer; no hand-out before all confirm | a false entry was born |
| one seal†; the erased key for one use, on a disk that keeps only the reservation†; no marks at a load†; whole marks†; marks that name their string†; the lock† | a second pool |
| in a process that outlives its disk, one Load for a name with the end at a taking (section G11), against a false deal on the new disk†; one reading of the marks, against marks that return to zero under the process†; this reading with the tag on the string and the end at a taking, against a false deal on the new disk†; marks under the name of the pool, beside a second key | a second pool |
| a drop that reaches loaded values, with the end at a taking and with number and deal in a word; these with the lock on $`g`$, at a drop by another process | a word for a false deal signed on the true share |
| after a drop, the erased key with the tests on marks and trace at birth, with a drop that keeps both, or with the trace once marks are lost†; six tests (the oldest digest, no other key under $`g`$, the lock on $`g`$, the trace, old marks, the tag on the string) on a false deal beside the true key | a second pool |
| $`T`$ members, at Keys and at the request, with the weights for the size of the set; weights modulo $`p'`$† | a set that no count covers signed, and the key showed, 2 of 2 each (the longer rest of a set of $`T - 1`$ members passes the key check at Keys in [92% or more of draws](../code/calc/variants/short_set_rests.py), 24% on row 178, and a failure stops the key); no signature formed |
| a rising set, with the test that its keys differ; $`T`$ members in a listed set, with the tests and the weights of the row above; tested values for their own set only | the key |
| $`BK_b \le A`$ | a larger pool was tossed |
| the own task | two tosses under the task of one set and an early key, on the marks of two sets, and no ready pool |
| the form from the row; the early mark | three tosses with no mark |
| the late mark; the flag, not the first request; the test of the count, early and (where both pools are kept) late; the end at a failed write† | a second pool |
| one mark for a pool; the mark after the approval; the approval of a pool | an honest run stopped; a set was spent with no approval; the same |
| no unmarked pool of a spent set; distinct heads (the newer pool takes the head); a pool taken once, on rows with two pools (the take goes to a signer whose last pool is another one, so the tests of section J7 pass); a drop of pools of the own set only | a marked pool was lost in one step |
| the own entry; secrets open their commitments; the proofs on key blocks with the last echo and the weighing of links | a toss that cheaters chose; the same; a pool ready on two lists |
| the weighing of links; the sum of the shares of a link; the own share | a release outside the window |
| the approval; the own $`\mu`$; key and set of the approval | a forgery, which a stock verifier accepted at full size; the same; a word for another key or set signed |
| the state at Commit and at steps 6, 7, 8 and 9 | two proofs on one block; two responses on one nonce, and so the key; two scores; two proofs; a release after a drop |
| the drop on a lane; of scored blocks too; the lane from $`b`$; seeds with proofs | two blocks waited |
| seeds; the sum in its tree; the bound $`\mathsf{e}`$; the own seed; the steering again | a release off the pick |
| window; own score; proofs; all $`T - 1`$ of them; the own statement; the place of the leaf | a release outside the window (in 7 of 18 plays for the place of the leaf) |
| the test of the ledger; each root; the kept challenge; one act† | a ledger over $`\mathsf{U}`$, in 5, 5, 4 and 1 of 6 plays, where a sum read at Prove stands for the race of one act |
| the content in the label, with the scores and shares in it | one label served all calls, and the key showed |

**Table 4.** Moves of the coordinator, the network, $`T - 1`$ cheaters and a second dealer, at 3 of 6 and 4 of 7, on descriptions that the adversary names, played on [the toy](../code/calc/variants/glaze_counted_toy.py). A rule is dropped at all steps that test it. Each move fails in all plays under all rules and works with the rule of its row dropped. Rules joined by *with* are dropped together, and the move fails with any one of them kept. Moves marked † need a damaged disk, a copy, a second process or another implementation.<sup>[measured](../code/calc/variants/glaze_counted_toy.py)</sup> The table takes a dealer that waits for all hosts. After the first time of a reservation a silent host is lost, and a false entry can be born there.

The toy discovers no move against the rule on a place below $`N`$, since there is no identity key at place $`N`$. It discovers none against the stored did at an import either, a case that the link of an honest dealer covers. When a foreign task runs in one session, a pool stays with the tested $`B`$, and the final check fails any pool on two files or two sets. This move works in 0 of 6 plays, even with the proofs on key blocks dropped. With those proofs left in, they are the first to refuse it. Regarding lanes, seeds without the proofs and proofs without the seeds each keep one block, and Lemma B1 uses the seeds. Marks restored from a copy give rise to a second pool in both plays and under all rules. This heads the limits in section 8.

The figures are protected by three more rules. Because the toss reveals the rotations, a later mark under an early row lets the coordinator toss many pools and keep the best, and a level fitted at $`Q_{\rm e}`$ does not account for this. A second row, a larger set or pool, another form of the proof or another layout adds attempts or errors not covered by any figure. A point drawn below $`q`$ and reduced afterwards is not uniform modulo $`p'`$, which makes step 6 of Lemma G4 fail. All rules of J, G and N continue to apply.

A caller must keep the following.

- A mark on disk for every signer set, written before the reply leaves. Marks are born once, at zero, in the durable act that stores the key (step 13 of a run, or the import of a deal), and one process holds them. A process that is forked from it holds none and keeps nothing that was loaded or formed.
- No store that has been restored or copied signs again. A backup or a copy gives the counts a second life, after which Lemmas B1 and B2, and with them Theorem B, do not apply. Losing a disk ends the party's service. It gives the counts a second life only if a rule of Table 4 has been dropped. As [the lower bound on memory rules](lower-bounds/memory-rules.md#3-the-attack-on-counted-rows-with-no-marks) shows step by step, a coalition learns the key from the signatures of many sets when no count is kept. On [a toy](../code/calc/variants/memory_rules_toy.py) at 3 of 5 that models releases as ideal normal values and never forms a signature, the key shows after 3,000 turns of all sets without a mark.
- For all its parties, a host takes each public key from exactly one deal or run, and in every process a drop reaches everything that was loaded. Failing this, an approval for a false deal [signs under the true one](second-committees.md#glaze).
- Every request for a pool is approved. In both plays on [the toy](../code/calc/variants/glaze_counted_toy.py), under all rules, an early-form session spends its set without any message to sign.<sup>measured</sup>
- Once used up, a set stays used up. Its pool ends when its blocks run out, at the ledger's bound or at a restart. A cheater can spend it block by block, and no step grants the set another pool. Under all rules and in both plays on [the toy](../code/calc/variants/glaze_counted_toy.py), a restart used up a set, as did a cheater.<sup>measured</sup> An implementation holding one pool at a time ends a marked pool whenever the set changes.

## 8. Limits and open steps

N's limits apply here as well, and the gravest is that marks must never roll back. Giving all marks a second life breaks (2′), whose value is then 1.18 to 1.53, so the conditions of section 5 fail and Theorem B ends. Each further life also puts $`Q_{\rm r}`$ more releases into $`\Lambda_{\rm r}`$ and $`Q_{\rm e}`$ more attempts into the cost of the abort at $`\mathcal{B}`$. In the early form it adds $`Q_{\rm e}`$ to the power of $`Z`$ and to each statistical term as well. Restoring one party once adds to (2′) 0.0024, 0.0009, 0.0008, 0.0017 and 0.0012 on rows 176, 177, 181, 185 and 186, and 0.089 on row 178. On all rows and parts the room left in (2′) is 0.0004 to 0.0008, and in the parts that break it is 0.00045 to 0.00073. The added count equals the term of $`\Pi_0`$ for the one set in which the restored party is the only honest signer and the other $`T - 1`$ are corrupt. On the other eight rows one restore is tolerated, but two are not. After one restore, with full ledgers at one root and on whole matrices, the key keeps 0.97 of $`\rho^2`$ on row 178 and 1.000 to 1.016 on rows 176, 177, 181, 185 and 186; on those five rows only the bound breaks, and the variance stays at $`\rho^2`$. With the slots of Lemma 4 in N it keeps 0.999 on rows 176 and 185, so there this holds for ledgers alone, and 1.000 to 1.001 on rows 177, 181 and 186.<sup>[computed](../code/calc/variants/glaze_counted_restore.py)</sup> After all marks have had 2, 4, 16 and 256 lives, the key of row 177 keeps 0.88, 0.75, 0.52 and 0.24 of $`\rho`$ on whole matrices, and 0.87, 0.74, 0.52 and 0.24 with the slots of Lemma 4 in N. These figures hold in the linear model on normal values, with every set at a full ledger at one root. The bound (2′) guarantees only a floor of 0.86, 0.69, 0.39 and 0.10. Across all rows, the key keeps 0.87 to 0.94, 0.71 to 0.85, 0.42 to 0.62 and 0.12 to 0.27 of $`\rho`$.<sup>[computed](../code/calc/variants/glaze_counted_restore.py)</sup>

Sets are consumed by outages and by cheaters, and the key is capped. In the early form, a cheater or the coordinator who breaks off one approved session of the engine after step 3 spends a set, without any message to sign. The engine does not run its tests E3 to E5 until after this step, with the effect that an honest session of 17 parties spends its set by chance [up to 0.34% of the time](../specs/moulin-unaided-engine.md). Acting without accomplices, the coordinator can exhaust the key entirely in $`n_{\rm P}\binom{N}{T}`$ small sessions, 27,132 at 13 of 19, unless the callers refuse them.

The limits of G and J all still apply. Key generation is open to veto by one party, and [the option against the veto](glaze-group-keys.md#9-an-option-against-the-veto), which ties shares to the image modulo $`q`$, is closed to a key modulo $`p'`$. Because large sets do not sign here, each test signature against the veto uses up a set. A lost store cannot be repaired, no nonce may ever become visible, and aborts are not identifiable. The proof is static and classical and applies to parties that are never cloned or reset; strong unforgeability is not among its claims.

Two steps are open.

- *Large sets.* In N, sets of more than $`N - z_0`$ parties may sign without a count. Their rows keep $`Q_a`$ in every term. Nothing here checks these rows.
- *The hedge.* The model takes the bytes to be uniform, as Theorem A does.

*The Lean model.* Lean proves [the bounds on a charge and on a ledger](../lean/Glaze/Counted/Statement/Ledger.lean) that Lemma B1 (b) draws on, for both formats, and, as arithmetic, [the budget, the weights, the counts and some ranges](../lean/Glaze/Counted/Statement/Rows.lean) of all fourteen rows. It [lays the three rules](../lean/Glaze/Counted/Statement/Rules.lean) over the steps of the joined form on ML-DSA-65, with the key of that form, an ideal check standing in for pools and proofs, static corruption, and marks that never roll back. On all paths of this game it proves [Lemma B1](../lean/Glaze/Counted/Main.lean#L12 "Glaze.Counted.marks, ledgers, lanes, closes") and [Lemma B2 (a)](../lean/Glaze/Counted/Main.lean#L16 "Glaze.Counted.counts"). For Lemma B1, part (c) comes from the proofs of all other members, and the seeds play no part. [Controls](../lean/Glaze/Counted/Statement/Controls.lean "twoWait, twoPools, releases") remove, singly, the drop of a block, the early mark, the test of the count and the test of the ledger. The parts of Lemma B3 that Lean proves are [the factor of one release](../lean/Glaze/Counted/Main.lean#L23 "Glaze.Counted.rippled") on rows 171 to 178, with exact draws, cosets of nearly equal mass, $`p_{\mathcal{B}} = 2^{-195}`$ for an event on all honest nonces and $`\varepsilon = 2^{-25.69}`$ on row 178, and, as arithmetic, [the figures](../lean/Glaze/Counted/Main.lean#L24 "Glaze.Counted.losses") $`\Lambda_{\rm r}`$, with an extra 0.0001 on row 183. These two claims are not inputs to any game. Lemmas N1, N4 (a) and N5, on which Lemmas B4 and B5 depend, appear [in Lean](../lean/Glaze/SetCounts/Statement.lean) for a dealt key with exact draws and each prime modulus over $`N`$. There the rules of Lemma N3 are assumed, and there is no game of parties. The proofs of Lemma B2 (b), of the product over releases and the abort in Lemma B3, of Lemmas B4 and B5, and of Theorem B and its corollary are written on paper, and Lean proves no bound on forgery in this form.

## 9. Sources

The credits for the parts are in three files, J, G and N. From N comes the observation that a bound on prepared attempts lowers the level. In this setting the bound relaxes each statistical condition as well, and a ledger puts a bound on the releases over which the ripple is paid.
