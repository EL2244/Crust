# Glaze for $`2^{44}`$ attempts: the lasting forms

Corollary 1, proved in this file, says that the theorems on Glaze's lasting engine key and on finished coins hold on the rows for $`2^{44}`$ attempts of each party. The file works in the model of those theorems (static corruption of up to $`T - 1`$ parties, an untrusted coordinator and classical queries) and assumes what they assume. In addition it provides the inputs that a party tests on these rows, the layout of a merged block and four more rows. Corollary 1 (a) underlies [the proof on samples](glaze-sized-samples.md), and [checked coins](glaze-samples-checked.md) and [eager proofs](glaze-samples-eager.md) use it by way of that file. Table 1a goes into [the proof on a menu](glaze-menu.md), and [the set-up on modules](glaze-lasting-setup-modules.md) applies the late form to its stores.

Glaze sized for $`2^{44}`$ attempts from each party is a [short-life form](../ideas/test-hidden/glaze-sized.md), whose test spans around seven deviations, down from nine. [The file on its rows](glaze-sized.md), SZ, lays those rows out for Glaze. In this file they run on Glaze's lasting engine key and on finished coins. Names and letters are unchanged from SZ, and a Theorem 1 or a Lemma 1 to 3 cited without another source is SZ's. Section 1 holds Table 1a of new inputs, and with it the lists, the merged layout and rows 81 to 84 that the table names. Table 1 and Corollary 1 then lift the theorems on the lasting key and on finished coins to these rows. Section 2 gives the limits.

## 1. The lasting engine key and finished coins

We write L for [the file on the lasting engine key](glaze-lasting-pool.md), LS for [its set-up](glaze-lasting-pool-setup.md) and FC for [finished coins](glaze-finished-coins.md). A result with a letter, such as Theorem Q1 or Lemma T, is that of the file named beside it, and Theorem 5 and Corollary 6 are L's. Corollary D2 and Lemma C-B2 (b) are the results that SZ cites under those names, and TP is [the file on the tossed proof](glaze-tossed-proof.md), whose Lemma B1 (b) L's Theorem Q6 reads. A session keeps every step, message and constant. Only the layout of a merged block under the tossed proof changes, and it is given below. The tables of inputs of L, LS and FC stand, and the rows of Table 1 of SZ on lists and rows join them. SZ's allowance is not carried over. Four rows are new.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| take a description or a deal; Load; a verifier's group | list | tested | as in SZ; rows 81 to 84 only in the lists below, in the plain form and without the allowance; their records end as those of SZ, with the three fields zero |
| task (L); step 1 (FC) | variant | formed | from the records of the list; the step is refused if they name the allowance |
| step 1 (FC); task (L); start of a pool of J or S | family | picked | approved by the caller, and refused unless the loaded key admits it: finished coins only on a key on groups whose list is one of the lists below; no task of L and no pool of J or S on rows 81 to 84 |
| task (L) | layout of a block, with its counts of tests, positions, coefficients and words | formed | plain: that of J or of L; tossed with a key block: that of the record; tossed and merged: the layout below |

**Table 1a.** The new inputs. A refusal on a public value, at a description, a deal, a load or a task, changes nothing, and all other refusals act as in the base.

The row on the variant bars finished coins from each key whose records name the allowance, since no step there takes a charge. If that row were not there, one pool could issue lists beyond the allowance without any message being approved, given that a list spends no coin and one approval of a row and set covers all of its lists. In a toy run, one pool issues 513 lists that sum to 131,328 attempts, more than an allowance of $`2^{17}`$, while no message is approved; with the rule in place, no list runs on such a key.<sup>[measured](../code/calc/variants/sized_finished_toy.py), [output](../code/calc/variants/sized_finished_toy.out)</sup>

Since no party counts attempts, the count is left as a premise. On a lasting engine key with no allowance the caller rations sessions, by [section 6 of the specification](../specs/glaze-sized-forms.md#6-what-the-caller-must-ensure). With finished coins it falls to the caller to ration lists, counting them together with the pools of J and S under the key, as a list spends no coin and pools bound no count.

*The lists for finished coins.* The only lists on which finished coins run are these: a list of one row, which is a row on groups of Table 2 of SZ or one of rows 81 to 84, or row 82 with row 46, row 83 with row 68, or row 84 with row 66, with rows 46, 66 and 68 taken from Table 2 of SZ. Rows 81 to 84 appear in no other list. For such a list, $`K_b`$ is the least of its rows.

*The merged layout.* The 2,099 entries (2,096 in the late form) fill 84 rows of 25, with six pairs of rows. A row and the blind polynomial have degree 29, each $`\mathsf{Q}_\rho`$ has degree 82, and the 105 columns fill three layers of 35, so $`d_0 = 42`$. A masking polynomial takes four columns, of which the last has eight coefficients, a tree row has 35 values and eight random ones, and the blind column moves along 25 dimensions. The tree holds 90 tree rows on $`2^{13}`$ leaves, a block has eleven tests, on 990 coefficients, and eight positions, and a tree takes over 16,000 queries. Then $`\varepsilon_{\rm deg} \lt 2^{-91.8}`$ and $`\varepsilon_{\rm pos} \lt 2^{-61.8}`$, the hashed errors sum to under $`2^{-195.0}`$, and 64 words fall short with chance under $`2^{-570}`$. A proof takes 18.0 kB in place of 21.1.<sup>[computed](../code/calc/variants/sized_lasting_prices.py), with controls</sup>

| Place | It reads | Here |
|-|-|-|
| L: Lemmas 1 to 4, Theorem 5; LS: Lemma T | $`Q_{\rm run}`$, $`Q_h`$, $`Q_{\rm g}`$, $`R_{\rm s}`$, the count of stores, the caps on slots, groups and signers | as printed: a run that ends before its toss counts no attempt, so $`Q_{\rm run} \le 2^{64}`$ stays |
| L: $`\mathsf{MLWE}_{\rm last}`$ | modulus, rank, errors; a sample for each query | as printed; it reads no row and no count of attempts |
| L: Theorem Q1 | Theorems S, A, H, B at their marks | Theorem 1 in their place |
| L: early order, Lemma Q3 | complete lists | Lemma 1, by part (a) below |
| L: Lemma Q4 | $`P^{-4}`$ for each attempt | $`QP^{-4}`$ |
| L: Lemma Q5 | $`Z_b`$, $`f`$, lack, $`g`$ | $`Z_{r,h}`$ and the $`g`$ of Theorem 1 |
| L: layouts and groups | chains of 6 to 23 bits, $`n_7 \le n_{\rm s}`$, 16,384 slots, 64 groups | the rows have 8 to 19 bits; a block takes about 1,400 slots at most |
| L: Corollary Q7 | a merged layout with errors under those of Theorem B | the layout above, by part (b) below |
| FC: Theorem Z | attempts of lists; $`Q_a\varepsilon_{\rm c}/K_b`$; a class of keys on groups | part (c) below |

**Table 1.** Each place that reads a count, a row, a block or a cap.

**Corollary 1 (any set).** Take for (a) and (b) a list of rows of Table 2 of SZ, and for (c) one of the lists for finished coins, without the allowance, and any $`Q_{\rm p}`$ with $`mQ_{\rm p} \le 2^{72}`$.
- (a) Theorems Q1 and Q6 of L hold with Theorem 1, read at this $`Q_{\rm p}`$, in place of the theorems that Q1 names, where a party counts the attempts of a session when it opens its secret of Toss, or its early secret.
- (b) For the merged layout above, Corollary Q7 of L holds with the $`\mu`$ and the added term of Theorem 1. In this setting its two layouts are this one and the tossed layout of SZ. For tossed lanes, one may read the $`Q_{\rm g}`$ of Theorem 5 as $`mQ_{\rm p}/K_b`$. At $`Q_{\rm p} = 2^{44}`$ its term is then at most $`2^{-82.7}`$, rising proportionally with $`Q_{\rm p}`$ until it reaches its value in L.
- (c) Theorem Z of FC is valid on the rows on groups of Table 2 of SZ and on rows 81 to 84, with a party counting the attempts of a list when it opens its secret. The terms $`\mu`$, $`\Lambda_{\rm r}`$ and $`n_{\rm h}`$ are taken from Theorem 1, in the remaining terms $`Q`$ becomes $`mQ_{\rm p}`$, and the check adds $`mQ_{\rm p}P^{-4}/K_b`$. As the paragraph after Theorem Z permits, pools of J and S may run next to lists under such a key, on its rows of Table 2 of SZ. When they do, $`Q_{\rm p}`$ counts the attempts of lists and of pools as one total.

In (b) and (c), $`K_b`$ is the least on the list.<sup>proof, as changes to those proofs and at their marks; constants computed for [the layout](../code/calc/variants/sized_lasting_prices.py) and [the rows](../code/calc/variants/sized_finished_rows.py)</sup>

*Proof.* (a) Theorem 5, Corollary 6 and Lemma T read no attempt, row or block but through the caps, which the task tests. The proof of Q1 reads Theorems S, A, H and B at places that read no row and no count, and Theorem 1 changes no step. Corollary D2 changes the grid step, the end and, in part (a), the draws of the key and their figures, and reads no pool, so Theorems S, Q1 and Q6 hold with it. For Lemma 1 in the early order, a party passes the echo that opens the secrets only if all of $`H`$ have opened theirs on its digest. So Commit and all later steps run on a complete list, which takes the place of the ready pool in the proof of Lemma C-B2 (b), and a release lies in a block of such a list. On other lists a party has sent commitments, its secret and messages of the session, which from Game 1 on read no nonce, direction or rest, since a leaf is formed when it opens. In the tossed form the secrets of Toss open in the echo of toss 2 and the early secrets in that of toss 1, so a complete list has a complete early toss, where a block pays, by Lemma B1 (b) of TP as Theorem Q6 reads it. Lemmas Q2 to Q5 read a row through $`n`$, the comb, $`K_b`$, $`f`$, the lack and $`g`$, block by block. Blocks side by side and pools side by side are choices of the adversary there: each block has its state, each call its group, and each pool its signer.

(b) The proof of Q7 reads counts and degrees, which stand above, and asks that both errors lie under those of the tossed layout, $`2^{-77.1}`$ and $`2^{-58.9}`$. An honest party accepts a Check only if all of $`H`$ sent on its view, so on a complete view, and a block has at most one, by Lemma B1 (d) of TP. Each of the $`h`$ members tests lanes of its own on it, and Lemma 1 (a) sums these.

(c) Game 8 pays when a list completes, a release needs a complete list by Lemma Z5 of FC, and a content fixes ld, so a pick lies on a complete list too. Lemma 1 (a) holds for lists, since a party opens once for a name, and it sums lists and pools alike. On other lists a party may commit, reveal and score. Each such attempt lies in a list on which some honest party opened, so there are at most $`mQ_{\rm p}`$, and terms for one signer count once for each opening. Each member tests one guess in the check of a block that it listed. FC orders no two blocks but the first, which a party fixes in one act, so blocks side by side are a choice of the adversary. Lemma 3 gives the classes on ML-DSA-65, and that of row 81 is checked under Table 2. Two rows of a list share the sum of Lemma 1 (a), and a pool serves rows of one coin. At $`Q_{\rm p} = 2^{44}`$ the rows have $`\mu \le 0.32`$ and $`\Lambda_{\rm r} \le 0.005`$, which keeps the loss under 0.5 bit beside $`\log_2R`$. $`\square`$

Corollary Q8 of L is not brought over, so [a key with a store runs no other family](../specs/glaze-sized-forms.md#6-what-the-caller-must-ensure): no pool of J or S and no pool of FC runs under it, whether before, beside or after the store.

The four new rows are in Table 2.

| row | format, widths; $`T`$ of $`N`$; $`h_{\rm g}`$; signers | deviations: first; second; centred row | $`B`$ | $`m_1`$ | $`s_{\max}/10^6`$ | $`D_0`$ | $`\Lambda`$; $`n`$; $`K_b`$ | bar | $`\mu`$ | $`\varepsilon`$; $`\varepsilon_{\rm f}`$ | loss, bits |
|-|-|-|-|-|-|-|-|-|-|-|-|
| 81 | 65, (5.141, 1.702); 17 of 25; 4; 21 | 117,500; 28,500; 50,000 | 0.09909 | 114 | 1,507 | 0 | 3.251; 15; 24 | 968 | 0.317 | −44.7; −137.6 | 0.481 |
| 82 | 65, (5.141, 1.702); 13 of 19; 3; 16 | 112,500; 27,500; 50,000 | 0.09233 | 140 | 1,413 | 0 | 2.640; 13; 12 | 992 | 0.320 | −44.1; −137.2 | 0.486 |
| 83 | 87, (0.7, 0.45); 17 of 25; 4; 21 | 95,000; 23,500; 50,000 | 0.03634 | 48 | 710 | 0.0100 | 1.197; 9; 4 | 1,016 | 0.316 | −32.1; −137.6 | 0.485 |
| 84 | 87, (0.7, 0.45); 13 of 19; 3; 16 | 95,000; 23,500; 45,000 | 0.03345 | 44 | 680 | 0.0112 | 0.957; 8; 4 | 1,016 | 0.315 | −32.1; −137.2 | 0.482 |

**Table 2.** Rows for the plain form of finished coins, on the comb of 64 points, with far formed from the own level. Exponents are base 2, and the last three columns are rounded up.<sup>[computed](../code/calc/variants/sized_finished_rows.py), by the programs and controls of Table 2 of SZ</sup> Rows 82 to 84 have the classes of rows 46, 68 and 66. The class of row 81, fours at 17 of 25, is not in Table 3 of SZ, and Lemma 3 gives it on ML-DSA-65. Its budget is 0.99931, each copy has over 240,000 squared steps, the draws cost $`2^{-71.9}`$, $`\Lambda_{\rm emb} \lt 2^{-89.8}`$, and a weighted sum stays under $`2^{52}`$.<sup>[computed](../code/calc/variants/sized_finished_rows.py)</sup> The weights for 21 and 16 signers are those of Table 2 of FC, which read no width, and $`v`$ is that of Table 2 of FC. By the union bound a key fails its check with chance 0.5%, and one of the two checks of a list with 2%, which costs 0.03 bit in $`R`$.<sup>[estimated](../code/calc/variants/sized_finished_rows.py)</sup>

## 2. Limits

Here the rules and limits of [L](glaze-lasting-pool.md#9-rules-and-limits), [LS](glaze-lasting-pool-setup.md#6-rules-and-limits), [FC](glaze-finished-coins.md#7-rules-limits-and-open-steps) and SZ apply, except for those of L on pools of the joined form, as a key with a store runs no other family. For a lasting engine key, all coins are hidden by one secret, marks must never roll back and the set-up needs all $`N`$. For finished coins, the key is lost if a process is cloned or reset.

- A key with a store runs no other family, so the veto of the late form, a mark, a lost party or the cap on set-ups can end such a key while it is in use.
- Each row serves a set only after the key check on all listed sets.
- Past $`2^{44}`$ attempts of a party the loss grows as in Theorem 1, the terms that read $`Q_{\rm run}`$ do not move, and the term for tossed lanes rises up to its value in L.
- The counts of [section 4 of SZ](glaze-sized.md#4-beyond-the-count), up to which a level holds, take only the term of the core into account, and the terms of the lasting instance add to it. At the cap on stores the level on ML-DSA-65 can run out before $`2^{44}`$ attempts, in the late form on rows 72 and 74 and in the main form on each row, where [the stores cost up to 1.5 bits](../security/margins-games.md#premises-that-move-a-level) but the gap is 0.9.<sup>estimated</sup>

*Credit* is as in SZ, L, LS and FC.
