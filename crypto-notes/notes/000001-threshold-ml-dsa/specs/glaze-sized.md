# Glaze for $`2^{44}`$ attempts: specification

Glaze has a short-life form for $`2^{44}`$ attempts by each party, and this file specifies it: its rows, records, pools and the duties of the caller, written as amendments to [the joined form](glaze-joined.md) and [its tossed proof](glaze-tossed.md). [The forms on groups and lasting keys](glaze-sized-forms.md) reuse the keys, rows, pools and duties defined here. [The idea](../ideas/test-hidden/glaze-sized.md) explains why this form is smaller, and the steps given here are covered by [the proof](../proofs/glaze-sized.md).

*Words.* The *host* of a party is that of the joined form: the machine with one store that runs it, with all parties and processes that use this store.

## 1. What changes

"Section J5" is section 5 of the joined form, and "T2" is section 2 of the tossed form. Their conventions hold here, and all that this file does not name stays as it is there, labels too.

| Where | Change | Here |
|-|-|-|
| J2, rows and records | other rows and forms; nine more numbers in a record | 2 |
| T2, the argument of a block | 63 rows of 13, seven positions, eight tests | 3 |
| J6 and T3, pool | under the allowance, a test at the start and a charge at the first secret | 4 |
| J7 and T4, signing | seven positions at Open; under the allowance a signer takes only a charged pool; a coordinator may bind several blocks to one message | 3 to 5 |

An *attempt counts* at a party when the party opens the *first secret* of its pool. This is the secret of Toss under the plain proof, and the early secret under the tossed one. The proof takes as a premise that each honest party opens first secrets for $`2^{44}`$ attempts at most under one key, over all its hosts and processes. No step counts them.

## 2. Rows, forms and records

A list holds rows of Table 1 only, of one class as in J3, all with the same $`h`$ or all with none, and in one *form*: the plain or the tossed proof at the level 192, each with the allowance or without it (the *variant*). A fifth form, the kind 6 with no allowance, names keys for [commitments by one sample](../proofs/glaze-sized-samples.md). Its record holds kind and level as a tossed one does, and no start or signer of this file takes such a key. No other kind or level exists here, and no row of another file. All rows have cells of 11 bits, 32 centrings and ten moves, and all other numbers follow as in J2. Keys with $`N \gt T`$ on replicated pieces are dealt as in J3, at the variances that J2 names and these widths. At $`N = T`$ a piece has the squared widths as its variances.

| row | format, widths | $`T`$, $`N`$, $`T'`$; $`h`$ | dev1; dev2; dev0 | $`B`$ | $`m_1`$ | $`D_0`$ | slack | level; chain; $`K_b`$; comb | bar | v | $`a_1`$ |
|-|-|-|-|-|-|-|-|-|-|-|-|
| 41 | 65, (5141, 1702) | 7, 10, 7; – | 107,500; 26,500; 60,000 | 9,229 | 215 | 227 | 1,409 | 1,760; 11; 5; 64 | 1,006 | 1,856 | 64 |
| 42 | 65, (5141, 1702) | 13, 19, 13; – | 120,000; 29,000; 55,000 | 12,802 | 222 | 0 | 1,908 | 3,383; 15; 12; 64 | 948 | 2,246 | 256 |
| 43 | 65, (5141, 1702) | 17, 17, 17; – | 117,500; 28,000; 55,000 | 9,809 | 142 | 0 | 1,474 | 2,870; 14; 16; 64 | 978 | 1,000 | 128 |
| 44 | 65, (5141, 1702) | 17, 25, 17; – | 127,500; 30,500; 55,000 | 14,610 | 223 | 0 | 2,164 | 4,422; 18; 15; 64 | 868 | 2,402 | 512 |
| 45 | 65, (5141, 1702) | 17, 25, 25; – | 115,000; 27,500; 50,000 | 7,428 | 62 | 0 | 1,171 | 2,634; 13; 12; 64 | 990 | 353 | 512 |
| 46 | 65, (5141, 1702) | 13, 19, 13; 3 | 120,000; 29,500; 60,000 | 14,441 | 250 | 0 | 2,138 | 3,802; 17; 19; 64 | 926 | 2,939 | 512 |
| 47 | 65, (5141, 1702) | 13, 19, 13; 4 | 120,000; 29,000; 55,000 | 13,647 | 237 | 0 | 2,026 | 3,596; 16; 15; 64 | 948 | 2,552 | 256 |
| 49 | 65, (5141, 1702) | 17, 25, 17; 5 | 127,500; 30,500; 55,000 | 15,593 | 238 | 0 | 2,304 | 4,710; 19; 20; 64 | 868 | 2,736 | 1,024 |
| 50 | 65, (5141, 1702) | 17, 25, 25; 5 | 112,500; 27,000; 55,000 | 7,899 | 70 | 0 | 1,233 | 2,799; 14; 14; 64 | 998 | 384 | 1,024 |
| 51 | 87, (1000, 663) | 7, 10, 7; – | 95,000; 23,500; 50,000 | 4,996 | 116 | 229 | 860 | 950; 9; 2; 64 | 1,016 | 1,856 | 16 |
| 52 | 87, (1000, 663) | 13, 19, 13; – | 100,000; 24,500; 50,000 | 6,936 | 119 | 227 | 1,106 | 1,837; 11; 6; 64 | 1,008 | 2,246 | 64 |
| 53 | 87, (1000, 663) | 17, 17, 17; – | 97,500; 24,500; 45,000 | 5,343 | 69 | 222 | 893 | 1,568; 10; 4; 64 | 1,010 | 1,000 | 32 |
| 54 | 87, (1000, 663) | 17, 25, 17; – | 107,500; 25,500; 60,000 | 7,852 | 119 | 226 | 1,228 | 2,395; 13; 10; 64 | 990 | 2,402 | 128 |
| 55 | 87, (1000, 663) | 17, 25, 25; – | 100,000; 24,500; 45,000 | 3,692 | 39 | 0 | 716 | 1,312; 10; 3; 64 | 1,010 | 353 | 128 |
| 56 | 87, (1000, 663) | 17, 25, 17; 4 | 102,500; 26,000; 50,000 | 8,654 | 132 | 225 | 1,336 | 2,639; 13; 12; 64 | 984 | 3,034 | 128 |
| 61 | 87, (700, 450) | 7, 10, 7; – | 95,000; 23,000; 45,000 | 3,400 | 79 | 142 | 684 | 645; 8; 2; 128 | 1,018 | 1,856 | 16 |
| 62 | 87, (700, 450) | 13, 19, 13; – | 97,500; 23,500; 50,000 | 4,857 | 83 | 142 | 846 | 1,287; 9; 3; 128 | 1,016 | 2,246 | 32 |
| 64 | 87, (700, 450) | 17, 25, 17; – | 100,000; 24,500; 55,000 | 5,814 | 88 | 228 | 964 | 1,775; 11; 5; 64 | 1,008 | 2,402 | 64 |
| 65 | 87, (700, 450) | 17, 25, 25; – | 95,000; 23,000; 50,000 | 2,685 | 22 | 0 | 620 | 954; 8; 2; 64 | 1,018 | 353 | 64 |
| 66 | 87, (700, 450) | 13, 19, 13; 3 | 97,500; 24,000; 50,000 | 5,688 | 98 | 228 | 946 | 1,506; 10; 4; 64 | 1,014 | 2,939 | 32 |
| 67 | 87, (700, 450) | 17, 25, 17; 3 | 102,500; 25,000; 55,000 | 6,800 | 103 | 227 | 1,090 | 2,076; 12; 7; 64 | 1,002 | 3,598 | 64 |
| 68 | 87, (700, 450) | 17, 25, 17; 4 | 102,500; 25,000; 50,000 | 6,319 | 96 | 227 | 1,028 | 1,929; 11; 6; 64 | 1,002 | 3,034 | 64 |
| 69 | 87, (700, 450) | 17, 25, 17; 5 | 102,500; 25,000; 50,000 | 5,775 | 87 | 141 | 959 | 1,764; 11; 5; 128 | 1,002 | 2,736 | 64 |
| 72 | 65, (7200, 1475) | 13, 19, 13; – | 125,000; 28,500; 55,000 | 13,399 | 231 | 0 | 1,991 | 3,532; 16; 14; 64 | 954 | 2,246 | 256 |
| 74 | 65, (7200, 1475) | 17, 25, 17; – | 130,000; 29,500; 60,000 | 15,498 | 235 | 0 | 2,290 | 4,682; 19; 19; 64 | 902 | 2,402 | 1,024 |

**Table 1.** The rows, in the units of J2: widths, level and v in thousandths, $`B`$ in $`10^{-5}`$, $`D_0`$ in $`10^{-4}`$, and the slack in millions of units. They are those of [Table 2 of the proof](../proofs/glaze-sized.md#3-rows), less rows 57 and 58, which this file does not take, and row 63, whose pieces are too narrow for the sampler of the deal. Rows with a size $`h`$ are for [keys on groups](glaze-groups.md), and no deal or load that reads a digest takes them. The load that reads no digest does, and only the code for keys on groups may call it on them. That file fixes other rows, and [the forms on groups and lasting keys](glaze-sized-forms.md) give the classes and cd for these.

**The record** of a row is that of J2, with $`h`$ and v on groups, and with kind and level under the tossed proof. Nine numbers of 8 bytes follow: 13, 63, 4, 13, 7, 8 (width, rows, layers, $`\log_2`$ of the leaves, positions and tests of section 3), and $`a_0`$, $`a_1`$, $`a_{\max}`$. These three are $`2^{16}`$, the column of Table 1 and $`2^{17}`$ under the allowance, and else zero. So the seed of a deal, each entry, sn, the task and each statement name row, proof and variant. An entry names its form. A kept pass serves one form, and it binds the record in all forms but the plain one with no allowance, where it binds the number of the row.

## 3. The argument of a tossed block

T2 holds with these numbers. A row and the blind polynomial have degree 17, each $`\mathsf{Q}_\rho`$ has degree 46, and a mask takes four columns, the last of them 10 rows down. The 84 columns fill four layers of 21. The tree has $`2^{13}`$ leaves and 72 tree rows, each with 21 values and seven random ones. A block has eight tests on 576 coefficients, and seven positions, which are the first seven distinct words of 64. Place $`i`$ lies in row $`\lfloor i/13\rfloor`$ and column $`i \bmod 13`$.

| places here | hold the places of J5 |
|-|-|
| 0 to 134 | 0 to 134: $`\kappa`$, $`\nu`$, pad, radius, second index |
| 135; 136 to 139; 140 to 142 | 271, the first index; 529 to 532, $`\mu`$; 533 to 535, of $`\mathsf{y}`$ |
| 143 to 277 | 136 to 270: $`\phi`$, $`E`$, $`f'`$, $`n_1`$, top |
| 278 to 285 | 536 to 543, of $`\mathsf{y}`$ |
| 286 to 542 | 272 to 528, the direction |
| 543 to 601 | 544 to 602, of $`\mathsf{y}`$ |
| 602 to 816 | 603 to 817, the bits |
| 817, 818 | 818, 819, which are spare |

**Table 2.** Places. Values are drawn on the places of J5 and then moved, as in T2, and its spare place 135 falls away. The pairs of rows are $`(r, r)`$ for $`r \le 10`$, then $`(r, r + 11)`$ for $`r \le 10`$, then $`(r, r)`$ for $`22 \le r \le 41`$ and for $`46 \le r \le 62`$. The first part of a proof has 7,083 bytes, the second 3,234 before its nodes, and a cap 12,288. The first part has one unused bit and the second none, and an opening has at most 71 nodes. Weights have degree 12. The draws of T2 take 18 coefficients for the blind, 47 for each mask, seven values for each tree row and eight masks of 28 coefficients.

## 4. The allowance

A process keeps one *ledger* in memory. For each pair of $`g`$ and party it holds an integer al, the number $`a_1`$ and the number of the last word. Each act below is one act on the ledger, and acts come one at a time.
- *Enter.* The host hands over a loaded key of this variant. If the ledger has no such pair, it puts al $`= a_0`$, $`a_1`$ of the key's row and the number 0. Else nothing changes, and the key is refused if its row has another $`a_1`$, at a start too. No pair is erased while the ledger lives, where the proof allows it once the process holds nothing under the pair. So a drop of the key keeps the pair, and an entry of another deal under the same $`g`$ can bar a key until the process ends.
- *Approve.* A word of the application names $`g`$, party, set, message and a number, and the ledger reads no set or message. It is refused unless the pair is entered and the number lies over the last one. Then al becomes $`\min(a_{\max}, \mathrm{al} + a_1)`$, and the number is kept.
- *Start* (A0). After the tests of J6 on task and key, a start of $`B`$ blocks is refused if $`BK_b \gt`$ al. The session keeps $`BK_b`$, its pair and the name of its ledger, which no other ledger takes while the session lives.
- *Charge* (A1). The step that opens the first secret, on the reply to List or to Roots, makes all its other tests. Then, if $`BK_b \gt`$ al, the pool ends and nothing leaves. Else al falls by $`BK_b`$, and the secret leaves.

Nothing returns to al. The start of J6 refuses a key of this variant, and so does a signer that is handed a pool that was not charged. A key with no allowance takes the steps of J6 and T3, and a ledger refuses it.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| deal, install, load | list | tested | numbers of Table 1, rising, of one class, all with the same $`h`$ or all with none; one of the forms of section 2 |
| | variant | trusted; tested | named in the caller's approval of the deal, which the host keeps with the list; an entry names the same form, and its digest holds the record; a group takes it from the list under which its file is installed; the dealer adds proof and variant to its string, and each holder tests them against the approval |
| | columns of a row, layout, $`a_0`$, $`a_1`$, $`a_{\max}`$ | formed | from the code, by number and form |
| | an entry, where no digest is read | trusted | made for the form of the list |
| enter | the call | trusted | the host makes it, and no request does |
| | $`g`$, party, row, variant | formed | from a loaded key; refused with no allowance, or with another $`a_1`$ than the pair has |
| | al, last number | formed | $`a_0`$ and 0 at the first entry under the pair; no store, parent process, other pair or message gives them |
| approve | $`g`$, party, set, message | trusted | a word of the application, on a local call; the pair must be entered |
| | number | tested | over the last number of this pair; test, rise and write are one act |
| start | request, task, count, fresh bytes | as the base | J6; the key has this variant and its pair is entered |
| | $`BK_b`$; al | formed | from the approved request; (A0), which changes nothing |
| each reply | ledger | tested | the ledger of the start; another one changes nothing |
| | the reply | as the base | J6 and T3; a refusal ends the pool |
| first secret | lists | as the base | the own entry stands at the own place |
| | the charge | formed | the $`BK_b`$ of the session, on the integer of its pair; (A1), once |
| a signer takes a pool | pool | formed | from a session that was charged; then the tests of J7 |
| Roots to Answer, tossed | counts, degrees, lengths | formed | section 3 |
| Reveal | approval | as the base | it raises nothing |
| Score to Answer | all fields | as the base | level, window, slack and $`K_b`$ from the row of the pool; a block proves and answers once |
| coordinator | replies | free | it picks blocks and attempts by any rule on public values |
| restart | counts of ledgers and words, or of attempts | trusted | the caller's disk, by section 6; no ledger, session or pool comes back |

**Table 3.** [Inputs](definitions.md) that differ from the base.

## 5. Blocks side by side

A request names its block, and no rule orders two blocks. So a coordinator may send the requests of one step for several blocks in one round. It then calls the best passing attempt of each block, in the order of the steering scores, until one signs. The callers retire the blocks past Reveal that are not called, and their bound on open blocks (J8) holds the *stock*, the blocks that are committed before a message comes. Steps after Reveal ask for no approval, so a party can still answer on a block past Reveal, for its message, until its caller retires it. Rows 42, 46, 47 and 72 take two blocks at a time, rows 44, 49 and 74 four, and all others one.

## 6. What the caller must ensure

Sections J8 and T5 hold, with $`2^{44}`$ attempts of each party in place of the cap there. The $`2^{55}`$ starts that T5 names keep that cap and not this count. A copy that runs Call under two views lets the cheaters search for positions, at about $`2^{58.9}`$ hash calls, the inverse of the $`\varepsilon_{\rm pos}`$ of [the proof](../proofs/glaze-sized.md#2-the-theorem).
- *With no allowance* the caller rations pools, for example by approving under $`2^{28}`$ pools of at most $`2^{16}`$ attempts. One count on disk serves all hosts of a party, rises before the first secret opens and is never lowered. No step tests these numbers, and the caps of J6 admit up to 98,304 attempts in a pool.
- *Under the allowance* the caller approves the variant with the deal. A process holds one ledger, the host alone enters keys, and a word comes from the application on a local call. Its number comes from the application's record of its decisions, and no rule on stalls or requests makes a word or a new process. At each party under $`2^{27}`$ ledgers may enter a key, and under $`2^{43}/a_1`$ words may be taken, each counted once for each ledger that takes it. The caller keeps both counts on disk, over all hosts, in place of the count of attempts of T5. Each rises before the act that it counts, is never lowered, and outlasts a drop of the key and a new disk. No process is forked or copied.
- The caller approves each request, since a start that nobody approved can spend the allowance.
- Only the code for keys on groups makes a load that reads no digest, on entries that were made for the form of the list, variant included.
- The duties of J8 on a slip of the dealer and on the seed of a deal hold for each row.
- All entries of a key are made under one list. No row is added to a key later, and a key of another file takes no row of this one. A key of this file serves no start of another file, but for those of J6 and T3, of [pools on squares](glaze-squares.md) with no allowance, and of [the forms on groups and lasting keys](glaze-sized-forms.md) with their set-ups or [the one on modules](../proofs/glaze-lasting-setup-modules.md), whose duties and limits then join.

## 7. Limits

- The count is a premise. Past $`2^{44}`$ attempts the bound on the loss, in bits, doubles with each doubling of the count, and from $`2^{52.6}`$ on the bound is trivial. On ML-DSA-65 the level of the standard's instance holds, by estimated prices, up to $`2^{44.8}`$ attempts on rows 41 to 50 but 43, or $`2^{44.6}`$ on rows 72 and 74, and at a price half a bit lower only up to $`2^{43.5}`$ or $`2^{43.0}`$ ([the counts](../proofs/glaze-sized.md#4-beyond-the-count)).
- The widths (5141, 1702) define a separate MLWE instance, and no cost estimate exists for the instance of row 43, which uses integer errors. The keys of the rows in ML-DSA-87's format are narrower than standard ML-DSA-87 keys. Signatures under them are accepted by the category 5 verifier, but the keys are not secure at category 5.
- Until words or a new process refill it, the allowance can stall a party whose pools are burnt, and a cheater in one set can stall the other sets. It places no bound on copies of a pool.
- Keys on these rows are dealt, and they take none of [the hardened forms](glaze-joined-forms.md), so no process or pool may be cloned or reset. Pools on squares run only with no allowance.
- This form shares the limits of the joined form: static corruption, classical queries, listed sets that are all checked up front, and a pool for each set, which a cheater can burn.

*Differences from the proof.* The first load is replaced by Enter and no pair is erased, which means that fewer loads set the integer than the proof allows. The tests on $`a_1`$, on the ledger and on an uncharged pool read values of the host, and the most they can do is refuse more often, so Lemma A8 (c) covers each try. A group reads form and variant off its list, a list each holder has tested against the dealer's string. The fifth digest falls under Table 1 of the proof on samples. Both counts are lower, because section 6 asks that no rule on stalls makes a word or a process.
