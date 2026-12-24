# Glaze for $`2^{44}`$ attempts: groups and lasting keys

This specification covers running [the rows for 2<sup>44</sup> attempts](glaze-sized.md), a short-life form sized for $`2^{44}`$ attempts per party, under three other files, namely [keys on small groups](glaze-groups.md), [the lasting engine key](glaze-lasting.md) and [commitments by one sample](glaze-lasting-samples.md). For the idea, see [Glaze sized for fewer attempts](../ideas/test-hidden/glaze-sized.md). Section 6 lists the caller's obligations; sections 2 through 5 set out the forms, steps and inputs those obligations refer to, and section 7 the limits. [The proof on samples](../proofs/glaze-sized-samples.md) relies on section 6. The remaining proofs are [that of the rows](../proofs/glaze-sized.md) and [that of the lasting forms](../proofs/glaze-sized-forms.md).

*Words.* The *host* of a party is, as in the four files above, the machine with one store that runs it, with all parties and processes that use this store.

## 1. What changes

"Section Z2" denotes section 2 of the file on the rows. G, L and A denote the three other files, in the order above. Everything this file does not name, labels included, stays as specified there. The changes are:

| Where | Change | Here |
|-|-|-|
| Z2, forms | a fifth form, for the proof on samples | 2 |
| G2 and G5, classes and the reader of a record | the rows of Z2 with a size $`h`$, in both formats; one more class; five forms | 3 |
| L8, the merged block | under the tossed proof 84 rows of 25, eight positions and eleven tests | 4 |
| A, start | the key names the proof on samples | 5 |

On a lasting engine key a party counts the attempts of a session when it opens its secret of Toss, or its early secret under the tossed proof. The premise of Z1 reads this count, and no step keeps it.

## 2. The form on samples

A list may name the kind 6 at the level 192, with no allowance. Its records hold 6 and 192 where those of the tossed proof hold 4 and 192, and the three last numbers are zero. Such a key serves only section 5, with its set-up or [the one on modules](../proofs/glaze-lasting-setup-modules.md) (whose duties and limits then join, but for the two items of A9 that section 6 leaves out): the start of a pool of Z, a signer of Z, a ledger and the steps of section 4 all refuse it.

## 3. Keys on groups

The rows are 46, 47, 49, 50, 56 and 66 to 69 of Table 1 of Z. A class takes its line of Table 2 of G, or this one for row 47.

| $`T`$, $`N`$, $`h`$ | $`\alpha_1, \dots, \alpha_m`$ | $`2^{24}\gamma_{2,2}, \gamma_{3,2}, \gamma_{3,3}`$ for $`T`$ signers | for $`N`$ signers |
|-|-|-|-|
| 13, 19, 4 | 52.83, 86.72, 230.8, 296, 887.8, 177.6, 59.19 | 136,326; 13,831; 15,739 | 190,488; 0; 21,051 |

**Table 1.** The added class, from [Table 2 on keys on groups](../proofs/glaze-group-keys.md).

In ML-DSA-65's format a vector has five and six polynomials, and Sample runs on 44 lanes: it reads 64 strings of 680 bytes. The sums of G3 stay under $`2^{55}`$ at these widths, by [Table 3 of the proof](../proofs/glaze-sized.md#3-rows). This bound adds absolute values, so the part over subsets stays under $`2^{31}`$ in units of $`2^{24}`$. The digest cd takes the records of Z2. A reader forms cd for the plain, the tossed and the samples form, and for the first two with the allowance. It takes the form whose digest the bytes hold, and the last of this order at a tie. Then it refuses a form other than the one that the application approved. Pools, signing and the allowance are those of Z.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| deal | list, form | trusted; tested | the application's approval; rows of one class, with a line in Table 2 of G or Table 1 |
| read a record | rows, sets, cd | tested | as in G5; cd is the own digest in one of the five forms |
| | approved form | trusted; tested | kept by the host with the list, and never taken from the bytes; the form that cd names must equal it |
| | kid, did, $`\mathbf{t}`$ | as the base | G5, with $`k`$ from the format of the rows |
| read a store; form a key | all fields | as the base | G5; the entry takes the form of the record's list |
| a verifier's group | record, file | as the base | the group takes form and variant from the record |

**Table 2.** [Inputs](definitions.md) on groups that differ from G.

## 4. On a lasting engine key

Set-up, store, session, Check and coins are those of L. A key lists rows of Z2 under the plain or the tossed proof, with no allowance. The plain proof keeps the layout of L8. Under the tossed proof the entries stand on the places of the plain layout, in 84 rows of 25. A row and the blind polynomial have degree 29, each $`\mathsf{Q}_\rho`$ has degree 82, and the 105 columns fill three layers of 35, as [the search for the layout](../code/calc/variants/sized_lasting_prices.py) gives them. A mask takes four columns, the last 22 rows down. The draws of L8 take four spare places, 83 coefficients for each mask, eight values for each tree row and eleven masks of 43 coefficients. The tree has $`2^{13}`$ leaves and 90 tree rows, each with 35 values and eight random ones. A block has eleven tests on 990 coefficients, and eight positions, which are the first eight distinct words of 64. On the wire of L8, with elements of 44 bits, the first part holds 1,497 elements and 2,323 further bits, so it has 8,524 bytes with one unused bit. The second holds 473 elements of the test and $`8 \times 75`$ of the columns, so it has 47,212 bits before its nodes, at most 80, and four unused bits last. They must be zero. The tossed layout in the record is not read. No byte names this layout: the design in the task and the record of the row fix it, since sn hashes the record and no row of L has a record of this form.

A coordinator may send one step of several blocks in one round, as in Z5. Each call takes a group of its own.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| set-up, load, request, start | form of the signing key | formed | from the loaded key and its group; refused unless it is the plain or the tossed proof with no allowance |
| task | row, $`K_b`$, chain, comb, far | formed | from the row of Z2, which sn names with its record |
| Roots to Answer, tossed | counts, degrees, lengths | formed | this section |
| Commit to Answer | number of the block | as the base | L10; each block has its own state, and each call its group |

**Table 3.** Inputs on a lasting key that differ from L. A refusal on the form changes nothing.

## 5. With commitments by one sample

All steps, messages and constants are those of A, on rows of Z2 in the form of section 2. The slack takes 15 limbs where twice its value lies under $`2^{31}`$, and else 16. Blocks side by side are as in section 4.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| set-up, load, request, start | form of the signing key | formed | from the loaded key and its group; refused unless it is the form of section 2, which takes the place of the forms that L and A name at these steps |
| task; Prove, Answer | kind of proof; $`m_0`$, $`m_1`$, $`b`$, $`C_t`$, slack, limbs, counts | formed | the record of the row and the form of the store both name this proof; the tossed layout in the record is not read |
| Commit to Answer | number of the block | as the base | each block has its own state, labels and places, and each call its group |

**Table 4.** Inputs on samples that differ from A. Here the record holds the word that A leaves to a duty.

*With levers.* [The six levers](glaze-lasting-levers.md) run on these keys and stores as that file states them, with Table 4 for set-up, load, request, start, Prove and Answer. All blocks of a pool count at its toss, also those that wait for a word.

## 6. What the caller must ensure

Section Z6 holds, and so do G6 on groups, L11 in section 4, but for its item on pools of the joined form, and A9 in section 5, but for its items on one form for a key and on which keys serve. With levers, the duties and limits in [section 6 of their file](glaze-lasting-levers.md#6-duties-limits-costs-and-test-vectors) hold too, but for the same two items of A9. The limits of Z7, L12 and A10 hold for each form that builds on them. In addition:
- *The form* is approved with the deal, and the host passes it to each read of a record.
- *A key with a store runs no other family.* It serves no pool of Z and no [pool on squares](glaze-squares.md), before, beside or after the store. A key in the form on samples is refused there, and a key of section 4 is not.
- *The caller rations sessions,* since the allowance is not carried over. A count of starts under $`2^{44}/BK_b`$ keeps the premise, for the largest pool that the caller approves. A session holds under 512 attempts, so $`2^{35}`$ starts keep it on all rows. With levers the figures are 4,096 and $`2^{32}`$, and a key that ever runs levers keeps $`2^{32}`$ for all its starts, earlier ones too, or $`2^{44}/BK_b`$ for the largest pool of both kinds, so a key past this count takes no levers. The $`2^{55}`$ starts of L11 and of [section 5 of the tossed form](glaze-tossed.md#5-what-the-caller-must-ensure), and the $`2^{54}`$ of the file on levers, keep the caps of those files and not this premise. No step tests the count.
- *With levers* a process loads a store for one kind of session at a time, since two loads can erase a mark, and the host hands each reply of a session over once and in order.
- *In section 4, and in section 5* with levers or without, the caller retires each block past Reveal that is not called or whose call has stopped, by a rule on public values and before it approves another message, since later steps ask for no approval.
- *The trial* of L11 takes, in section 4 as in section 5, one set without each party in turn, and all its pools run under another coordinator than that of the set-up, since a cheater or the coordinator of a set-up can keep a veto that a set with this cheater, or a pool under this coordinator, does not show.
- *One build.* The vectors of G, L and A pin other rows, and builds that differ in a formed value of these rows or of the layout of section 4 can mark each other for good. So the dealer and all parties of a key run one build.
- *Seeds serve one description,* and so one form.
- *A dealt entry is loaded under its digest.* The load that reads none takes the form that its caller names, so only the step that forms a key on groups calls it. A dealer forms entries under one list, and no host builds a record or a store from parts, since such calls give a key another form or row.

## 7. Limits

- Keys are dealt, and each row serves a set only after the check on all listed sets.
- A new set-up needs all $`N`$ and no other family serves the key, so a veto, a mark, a lost party or the cap on set-ups can end a key in use. A trial can still pass beside several cheaters, under a second coordinator that sides with the first or with a cheater, or on errors that are fitted to its sets, and a failed trial does not show who cheated.
- On samples the bound on a false mark in the sessions of one party, over all first signatures that the count covers, is about 1% on row 49 and two fifths on row 65, for pools of eight blocks with two groups and of four blocks with one. Smaller pools, more groups and larger classes give more, and some give no bound. For a set that signs often, on full sessions made ahead, it is about four fifths on row 65.<sup>[estimated](../proofs/glaze-sized-samples.md#5-limits)</sup>
- The counts of attempts [up to which a level holds](../proofs/glaze-sized.md#4-beyond-the-count) are for the term of the core alone, and the terms of the lasting instances come on top. The figures here take the set-ups of L and A, and the set-up on modules has [losses of its own](../proofs/glaze-lasting-setup-modules.md#4-lemmas-and-theorem). On samples, at the cap on stores, $`2^{44.8}`$ falls to about $`2^{44.4}`$ for the core and to about $`2^{44}`$ with these terms. Rows 72 and 74 start from $`2^{44.6}`$, so at this cap their level can end under $`2^{44}`$ in sections 4 and 5.<sup>[estimated](../proofs/glaze-sized-samples.md#5-limits)</sup>

*Differences from the proofs.* The test of the approved form, and the tests on the form at set-up and load, only refuse more, on public values.
