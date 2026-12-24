# Glaze for $`2^{44}`$ attempts: counts, theorem and rows

This file sets out the counts, lemmas, theorem and parameter rows for the short-lived form of Glaze, what each dropped rule gives away, and the limits of the form. That form sizes the joint test for $`2^{44}`$ attempts by each party, an attempt being one nonce paired with one challenge. The parties do not track this count. For the idea, see [the page](../ideas/test-hidden/glaze-sized.md). [The specification](../specs/glaze-sized.md) and the proofs [glaze-menu](glaze-menu.md), [glaze-samples-checked](glaze-samples-checked.md), [glaze-samples-eager](glaze-samples-eager.md), [glaze-sized-forms](glaze-sized-forms.md), [glaze-sized-samples](glaze-sized-samples.md), [joint-rounds](lower-bounds/joint-rounds.md) and [memory-rules](lower-bounds/memory-rules.md) all get their lemmas and rows from this file.

We use the following abbreviations:

- J is [the joined form](glaze-joined.md).
- TP is [the tossed proof](glaze-tossed-proof.md).
- We write G for [the key on small groups](glaze-group-keys.md) and H for [its join](glaze-groups.md).
- S is [pools on squares](glaze-small-pool.md).
- C is [the counted form](glaze-counted.md).

Lemmas A1 to A12 are J's. "Lemma C-B2" refers to Lemma B2 in C, and Lemma G3 to Lemma 3 in G. Lemmas 1 to 3 are this file's, and all other lemmas and games keep the names that J gives them.

*Words.* The *host* of a party is that of [the specification of J](../specs/glaze-joined.md): the machine with one store that runs it, with all parties and processes that use this store.

## 1. What changes

**The count.** The *first secret* of a pool is the secret of step 3 in the plain form, and the early secret of step 1b in the tossed one. Let $`Q_{\rm p}`$ bound, for each honest party, the attempts of all pools under one key in which it opened its first secret, over all its hosts and processes. This is a count of the game. The rows of section 3 are fitted at $`Q_{\rm p} = 2^{44}`$, where those of J are fitted at $`2^{72}`$ over all parties.

**Rows.** Steps and messages are those of J, TP, H and S, but for the layout of a tossed proof. A list holds rows of Table 2 only, of one class, one form and one *variant*, with the allowance below or without it. The record of a row ends, after the fields of the base, in the numbers of its tossed layout and in three fields $`a_0`$, $`a_1`$ and $`a_{\max}`$, of 8 bytes each, which are zero without the allowance. So the two variants of a record have one length and differ. The list is fixed with the key, and no row joins it later. A reader forms the digest of the records for both and takes the variant that the bytes hold, at a tie the one with the allowance. A load that reads no digest takes only entries that were made for the variant of its list.

*Blocks side by side.* A coordinator may bind several blocks to one message in one round. It scores them in the next round, and calls the best passing attempt of each block, in the order of the steering scores, until one signs. A failed format then costs one more call and no new block, if another block has a passing attempt. No step changes, since a request names its block and J orders no two blocks.

**The allowance** ties $`Q_{\rm p}`$ to acts of the host and of the application. Put $`a_0 = 2^{16}`$ and $`a_{\max} = 2^{17}`$, and let $`a_1`$ be the least power of two over $`6e^\Lambda`$, for the largest level of the class in Table 2. A process keeps one integer $`\mathit{al}`$ in memory for each pair of $`g`$ and party, for all sets and rows.

- *The first load* of an entry or a store under this pair puts $`\mathit{al} = a_0`$. Later loads and Keys run as in the base and leave it. It is erased only when the process drops all that it holds under the pair, with all sessions and pools, and the last number of a word goes with it.
- *A word of the application that approves a message* puts $`\mathit{al} = \min(a_{\max}, \mathit{al} + a_1)`$, once.
- (A0) *A start* of a pool of $`B`$ blocks is refused if $`BK_b \gt \mathit{al}`$. This test changes nothing.
- (A1) *The step that opens the first secret* tests $`BK_b \le \mathit{al}`$ after all its other tests. If this fails, the pool ends. Else one act takes $`BK_b`$ off and lets the secret leave.

Load, rise, charge and erasure are acts on one integer, one at a time and each with its test, and no other step changes it.

**Table 1.** [Inputs](../specs/definitions.md) that differ from *the base*, which is J with [its specification](../specs/glaze-joined.md), and TP, H or S where the row or the task names them. Bold entries belong to the allowance. A refusal acts as in the base.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| take a description or a deal; Load; a verifier's group | version | formed | for a key generation two bytes that no other file takes, one for replicated pieces and one for groups |
| | list | tested | numbers of rows of Table 2; one class, one form and **one variant**; the digest of the own records is cd, in the description or in the record of a dealt key on groups, the digest of the description in eight steps, or that of the entry, as the base |
| | **variant** | trusted; tested | **named in the caller's approval of the description or the deal, which the host keeps with the list; a digest that is read must name the same; a group on a dealt key on replicated pieces takes form and variant from the dealer's string** |
| | all columns of a row, its layout, **its three fields** | formed | from the code, by the number of the row and the variant of the row above; no version, flag, message or store gives one |
| deal, key generation, Keys | verdicts on rests | as the base | the check at each listed row, before the key is used; at a deal, the dealer also makes the test on the length of a recentred key, which $`R`$ counts; no run, load or Keys repeats it |
| Load | **the start** | trusted | **the host starts the first load under $`g`$ and party, and no request does; later loads and Keys under this pair leave** $`\mathit{al}`$ |
| | **an entry, where no digest is read** | trusted | **made for the form and the variant of the list** |
| | $`\mathit{al}`$ | formed | $`a_0`$**; no store, parent process, other key, other party or message gives it** |
| | **last number of a word** | formed | **0; no store or message gives it** |
| approve | $`g`$**, party, set, message** | trusted | **a word of the application, on a local call; it names a pair that this process has loaded, and raises this one integer** |
| | **number of the word** | tested | **over the last number taken, which the process keeps in memory beside $`\mathit{al}`$; test, rise and write are one act** |
| request | set, row, $`B`$ | as the base | the caller's approval; the party forms the task, and the session keeps $`B`$ and the row |
| | $`\mathit{al}`$ | formed | **(A0)** |
| first secret | lists | as the base | the own entry stands at the own place |
| | the count of attempts | trusted | the caller's disk, by [section 6 of the specification](../specs/glaze-sized.md#6-what-the-caller-must-ensure), with $`Q_{\rm p}`$ for each party in place of the cap of the base; **counts of loads and of words take its place** |
| | **the charge** | formed | $`BK_b`$ **from the own task, on the integer of the pair of this session; (A1); test, charge and reply are one act over all sessions of the process** |
| later steps of a pool; a failure; a drop | all fields | as the base | **nothing returns to** $`\mathit{al}`$ |
| Roots to Answer, in the tossed form | counts of tests, positions and words, degrees and lengths | formed | from the layout of the row of the pool |
| Reveal | approval, $`\mathsf{e}`$ | as the base | **it reads the approval and raises nothing** |
| Score, Prove or Fix, Answer | all fields | as the base | level, window, slack and $`K_b`$ from the row of the pool; a block proves and answers once |
| coordinator | replies | free | it picks blocks and attempts by any rule on public values |

*Progress under the allowance.* The starting value $`a_0`$ is enough for one pool of up to $`2^{16}`$ attempts. A pool on squares that signs with probability 0.99 is paid for by one increment $`a_1`$.

After the first secrets are opened, a cheater can cut a pool short, and the charge is not returned. Concurrent pools can still end at (A1), by which point the other members have already paid. One integer is shared by all sets of a party, and through it a cheater in one set can stall the others. When that happens, the application re-approves a pending message or the host starts a new process, and the bound below counts both acts.

The caller approves each request. This approval guards the allowance against requests from outside, since otherwise a start that nobody approved could spend it.

*The tossed layout.* The 817 entries stand in 63 rows of 13, with the 131 pairs of factors in eleven pairs of rows and two spare places. A row and the blind polynomial have degree 17, each $`\mathsf{Q}_\rho`$ has degree 46, and a masking polynomial takes four columns. The 84 columns fill four layers of 21, so $`d_0 = 27`$. The tree has $`2^{13}`$ leaves and 72 tree rows, each with 21 values and seven random ones. A block has eight tests, so 576 coefficients, and seven positions. A proof is priced at 13,527 bytes in place of 16,398, and both prices hold a root of 48 bytes that the proof does not send.<sup>[computed](../code/calc/variants/glaze_sized_rows.py)</sup>

## 2. The theorem

Model, duties and wins are those of Theorem A, where $`H`$ is read in the $`m = N - T + 1`$ parties outside $`U^\ast`$. The claim on the allowance adds the trusted entries of Table 1 as duties: the caller approves the variant, the host alone starts a first load, a load that reads no digest takes only entries of the variant of its list, a word is local, and the caller counts loads and words. The game fixes the variant with the class. A forked process is a copy of state, which Glaze's model excludes. A pool is *whole* once its list is complete, or in the tossed form its early toss. Let $`Q_{r,h}`$ count the attempts of whole pools on row $`r`$ whose set has $`h`$ members in $`H`$. Let $`Z_{r,h}`$ be the $`Z`$ of J, or the $`Z'`$ of TP, on this row and at this $`h`$ alone. For a cost $`x_{r,h} \ge 0`$ put $`\langle x\rangle = mQ_{\rm p}\max_{r,h}x_{r,h}/h`$, over the listed rows and their $`h_{\min} \le h \le h_{\max}`$. Put $`Q = \langle 1\rangle`$ and $`\mu = \langle Z - 1\rangle`$.

**Lemma 1 (counts).** (a) $`\sum_{r,h}hQ_{r,h} \le mQ_{\rm p}`$, so $`\sum Q_{r,h}x_{r,h} \le \langle x\rangle`$. (b) In Theorem A, Corollaries A1 to A3, Theorem B of TP and Theorems H and S, each term $`Q_ax`$ or $`y^{Q_a}`$ may be read as a sum of $`x_{r,h}`$, or a product of $`y_{r,h}`$, over the attempts of whole pools. (c) Whole pools on row $`r`$ with $`h`$ honest members have at most $`Q_{r,h}/K_b`$ releases, and no other pool has one.<sup>proof</sup>

*Proof.* (a) Each of the $`h`$ members has opened its first secret in the session of a whole pool, and this pool counts once at each of them. (b) The proof of Lemma C-B2 (b) goes through the terms. It reads marks only to bound the attempts of pools that have a complete list or are ready, and a ready pool has a complete list (Lemma A6). In the tossed form a complete list has a complete early toss (Lemma B1 (b) of TP), a block pays $`Z'_b`$ when this toss completes, and the two added terms sum over complete blocks. H changes the key and no count, and S reads $`Q_{\rm run}`$ alone. The task names set and row, and all of $`H`$ in a whole pool hold one task. So the game knows $`r`$ and $`h`$ when a pool becomes whole. Lemmas 9 (b), A12 and B5 of TP bound one block at its own $`h`$, and the largest value over $`h`$ only served to print one number. (c) A release lies in a complete block of a ready pool, and Lemma A8 (a) gives a block one release at most. $`\square`$

**Lemma 2 (ripple and heavy draws).** Put $`\beta_{\rm r} = 2^{-18}`$, and give each row the figures $`\varepsilon`$, $`p_{\mathcal{B}}`$ and $`\varpi`$ of Lemma C-B3, with $`\varepsilon_{[s]}`$ and $`\mathcal{B}`$ read on the $`h_{\min}`$ least members of $`H`$ as in Lemma A11 (b). (a) Lemma 10 holds with $`\Lambda_{\rm r} = \langle x/K_b\rangle`$ for $`x = p_{\mathcal{B}} + (1 + 1.01\beta_{\rm r})^{\alpha'}(0.501\alpha'\varepsilon^2 + \varpi h2^{-77})`$, and the abort at $`\mathcal{B}`$ costs $`\langle p_{\mathcal{B}}\rangle(1 + 2^{-60})`$. (b) For each integer $`n_{\rm h} \ge 32`$, Lemma A12 (d) holds with $`n_{\rm h}`$ heavy draws, at the cost $`Q2^{-221} + 4Q2^{-240} + (e\mu/n_{\rm h})^{n_{\rm h}} + n_{\rm h}2^{-279}`$.<sup>proof</sup>

*Proof.* (a) The proof of Lemma C-B3 reads Lemma W2 (c), which Lemma A11 (b) gives for the product, and it pays one factor for each release. Lemma 1 (c) counts these. Read $`\mathcal{B}`$ at the pick of each attempt of a complete block, as Game 7 of J does. (b) A block makes a heavy draw with chance under $`K_b(Z_{r,h} - 1)`$, whatever came before, and these chances sum to at most $`\mu`$ on each path. In the tossed form the plain $`Z`$ serves here, by Lemma B5 (c) of TP. So $`n`$ draws or more have chance at most $`\mu^n/n!`$. The loops are those of J, at ratios under $`2^{12.4}`$. $`\square`$

**Lemma 3 (other widths on ML-DSA-65).** Theorem A and Corollaries A1 and A2 hold for keys of widths $`(5.141, 1.702)`$ on the variances of [Glaze's Table 3a](glaze.md#theorem), with grid MLWE at the deviations of Table 3. At $`N = T`$ Theorem A and Corollary A1 hold on the squared widths, with MLWE on discrete Gaussians at these widths. Theorem H and Corollary H1 hold in ML-DSA-65's format at these widths, on the numbers $`\alpha_z`$ and the weights of Table 2 of G, with MLWE of shape $`(6, 5)`$ with continuous errors at the variances $`\rho^2`$.<sup>proof; figures [computed](../code/calc/variants/glaze_sized_keys.py)</sup>

*Proof.* The proof of Corollary A3 lists the places that read a width. *The grid step* is Lemma E2 with the whole gap, as in Table 3a, and Table 3 gives its factor and the error of its map. *Lemma F* asks masses under $`1/9`$ in the first part, and they lie under 0.078. *The draws* of a deal and of five rounds stay under $`2^{-73.9}`$, and $`\Lambda_0 \lt 2^{-53}`$. *Key generation* also reads the budget and the grid step at the integer variances, which keep the figures of Table 3, the sizes of Lemma D (b), the bound on $`\mathbf{u}_0`$ and the factor $`1 + 2^{-60}`$ in Lemma F. Both widths lie under 7.2, so the first two stay, at the weights for 18 and 21 signers too, and $`\Lambda_0 \lt 2^{-442}`$ holds the third. Eight steps draw at the same figures, with their masks. *The key check and its floor* read widths through $`R`$ only, and the floor is a share of the mean squared length. *The ends:* Lemmas K, E1, E3 and E4 read no width, and the extraction reads the verifier's norms. On groups, Lemmas H1 and H3 read the budget and the least variance of a copy, which Table 3 gives, and the step that plants $`\mathbf{A}`$ is that of Lemma G3 in this format. In Lemma H2 read the count of Lemma F, on five polynomials and six rows, which gives $`2^{-889}`$. A polynomial of an honest share is zero with chance under $`0.078^{256}`$, inside the $`2^{-200}`$ of Corollary H1. $`\square`$

The widths $`(5.141, 1.702)`$ define a distinct instance on rung 3, MLWE with a distribution that differs from ML-DSA-65's. The instance of row 43 is not priced. On the remaining rows, the printed gate price is 0.9 bit higher than ML-DSA-65's (Table 3), and estimates like these can overshoot by up to half a bit. The keys in ML-DSA-87's format are priced in Table 3 at 242.8 and 221.8 bits in gates, under the [267.0](glaze-variants.md#ml-dsa-87) of ML-DSA-87's own instance, so they do not reach category 5.

**Theorem 1.** Take a list as in Table 1, a dealt key and any $`Q_{\rm p}`$ with $`Q \le 2^{72}`$. Theorem A holds with

```math
\begin{aligned}
\varepsilon_{\rm core} &= \varepsilon_{\rm mid} + e^{\mu + \Lambda_{\rm r} + \Lambda_{\rm grid}}\,e_{\rm s}^{(2T' + 2)Q}\big(\mathsf{Adv}_{\rm grid} + \mathsf{Adv}_{\rm ST} + \varepsilon_{\rm post}\big)^{1 - 1/\alpha'}, \\
\varepsilon_{\rm mid} &= (h_{\max} + 1)\varepsilon_2 + \langle h\varepsilon_{\rm f}\rangle + Q2^{-190} + \langle p_{\mathcal{B}}\rangle(1 + 2^{-60}),
\end{aligned}
```

where $`\varepsilon_{\rm post}`$ is the cost in Lemma 2 (b) plus $`2^{-304}`$, and $`\varepsilon_{\rm f}`$ is the row's bound on a failed honest proof. All other terms read $`mQ_{\rm p}`$ for $`h_{\max}Q_a`$, and $`Q`$ for $`Q_a`$. Lemma 1 (c) takes the place of $`Q_s`$. Corollaries A1 to A3, [Corollary D2](glaze-narrower-key.md#2-the-levelled-map), Theorems H and S and Corollary H1 hold with the same changes, each as far as it is proved. So do Theorem B and Corollary B6 of TP, but for its part on version 4, on the layout of section 1, with the added term $`Q((T - 1)\varepsilon_{\rm deg} + \varepsilon_{\rm pos})2^{-91} + Q2^{-400}`$. Under the allowance $`Q_{\rm p} \le a_0n_{\rm ld} + a_1n_{\rm ap}`$. Here $`n_{\rm ld}`$ bounds, at each honest party, the loads that set the integer, and $`n_{\rm ap}`$ the words of the application, each counted once for each such load under which it is taken. Rungs stay, with the instances of Table 3.<sup>proof, as changes to those proofs and at their marks; constants [computed](../code/calc/variants/glaze_sized_rows.py), the ripple on a grid; Lemma A9 (d) takes a [measured](../code/calc/variants/glaze_z.py) share</sup>

*Proof.* The lemmas of J, TP, H and S read a row through the conditions that section 3 checks, and Lemma A2 (c) reads the slack as a letter. Lemma 1 gives the counts, with $`\prod Z_{r,h} \le e^\mu`$. Lemma 2 stands for the constants of Lemmas A11 (e) and A12 (d), and Lemma 3 gives the widths. Corollary D2 changes only Game 9 and the end, and in part (a) the draws of the key, $`R`$, $`\Lambda_0`$ and the figures of Lemma F and of Corollary A1, which read neither the layout of a pool nor a step of TP. So both its parts join Theorems B and S, part (b) in the tossed form by the paragraph on other keys in TP. In Lemmas B1 to B5 of TP read 7 for ten, 8 for nine, 72 for 80, 576 for 720, 29 for 30, 13 for the 15 dimensions of the blind column, $`2^{-91}`$ for the cut $`2^{-90}`$, $`1 + \varepsilon`$ for $`1 + 2^{-40}`$ in $`g_0`$, and $`1 + 2^{-25}`$ for $`1 + 2^{-39}`$ in $`G`$. Their proofs read these numbers as letters. Then $`\varepsilon_{\rm deg} = 2^{-77.1}`$ and $`\varepsilon_{\rm pos} = 2^{-58.9}`$, the hashed errors stay under those of the key block, and 64 words fall short with chance under $`2^{-590}`$. S serves chains of 4 to 23 bits.

A refusal under (A0) or (A1) follows from the task, from earlier words of host and of the application and from earlier steps, which read sent bytes. So Lemma A8 (c) holds with it, and a pool that ends there has shown no secret. The game gives the order of blocks to the adversary, so it covers blocks side by side.

In the proof of Corollary B6 (b) a reader now forms four inputs of cd. After the fields of J or H a tossed record has the kind 4 and the level 192, and a plain one two numbers of its layout, none of which is 192. The variants differ in $`a_0`$. So $`g`$ names one form and one variant, and each process under $`g`$ keeps the integer.

For the allowance take one process and pair, from a load that sets the integer. It starts at $`a_0`$, gains at most $`a_1`$ for a word, by the test of its number, loses $`BK_b`$ when a first secret leaves, and never falls under 0, since the acts come one at a time. Sum over such loads. $`\square`$

For these values, $`2^{27}`$ loads and $`2^{43}/a_1`$ words ensure $`Q_{\rm p} \le 2^{44}`$. The word budget works out to $`2^{33}`$ for rows 49, 50 and 74, $`2^{34}`$ for the class of row 44 and $`2^{37}`$ for the class of row 64.

The value of $`a_1`$ is as follows:

- 1,024 on rows 49, 50 and 74;
- 512 on 44 to 46, 57 and 58;
- 256 on 42, 47 and 72;
- 128 on 43 and 54 to 56;
- 64 on 41, 52, 64, 65 and 67 to 69;
- 32 on 53, 62, 63 and 66;
- 16 on 51 and 61.

If the adversary may set $`\mathit{al}`$ to any value up to $`a_{\max}`$, at most $`n_{\rm cp}`$ times at a party, the bound increases by $`n_{\rm cp}a_{\max}`$. Copies of a pool are not accounted for in the bound.

The count is a premise. Theorem 1 holds for each $`Q_{\rm p}`$ with $`Q \le 2^{72}`$, with $`\mu`$ proportional to $`Q_{\rm p}`$, and the rows of section 3 are fitted at $`2^{44}`$. Parties do not stop at that count of their own accord, and a toss can run without an approved message. It is then up to the caller to either ration pools or run the key under the allowance. Under the allowance, no step caps loads or words, and the caller tallies them on disk. A caller can also make the premise hold by approving fewer than $`2^{28}`$ pools of at most $`2^{16}`$ attempts each and keeping the count on disk. Each count on disk serves all hosts of a party, rises before the act that it counts and is never lowered ([section 6 of the specification](../specs/glaze-sized.md#6-what-the-caller-must-ensure)).

## 3. Rows

All rows have cells of 11 bits, $`W = 3.5`$, 32 centrings and ten moves. Keys on replicated pieces take the variances of Glaze's Table 3a, at $`N = T`$ the squared widths, on row 63 by the row on the deal in [Table A on the narrower key](glaze-narrower-key.md#inputs-on-the-two-rows), and for 18 and 21 signers [the weights of key generation](../specs/glaze-keygen.md). Classes on groups take the numbers of Table 2 of G. Rows 72 and 74 keep the widths of J.

| row | format, widths | $`T`$ of $`N`$; $`h_{\rm g}`$ | deviations: first; second; centred row | $`B`$ | $`m_1`$ | $`s_{\max}/10^6`$ | comb; $`D_0`$ | $`\Lambda`$; $`n`$; $`K_b`$ | bar | $`m_0`$; $`b`$; $`v`$ |
|-|-|-|-|-|-|-|-|-|-|-|
| 41 | 65, (5.141, 1.702) | 7 of 10 | 107,500; 26,500; 60,000 | 0.09229 | 215 | 1,409 | 64; 0.0227 | 1.760; 11; 5 | 1,006 | 38; 44,088; 1,856 |
| 42 |  | 13 of 19 | 120,000; 29,000; 55,000 | 0.12802 | 222 | 1,908 | 64; 0 | 3.383; 15; 12 | 948 | 52; 44,692; 2,246 |
| 43 |  | 17 of 17 | 117,500; 28,000; 55,000 | 0.09809 | 142 | 1,474 | 64; 0 | 2.870; 14; 16 | 978 | 40; 44,516; 1,000 |
| 44 |  | 17 of 25 | 127,500; 30,500; 55,000 | 0.14610 | 223 | 2,164 | 64; 0 | 4.422; 18; 15 | 868 | 59; 44,952; 2,402 |
| 45 |  | 17 of 25, all sign | 115,000; 27,500; 50,000 | 0.07428 | 62 | 1,171 | 64; 0 | 2.634; 13; 12 | 990 | 30; 44,947; 353 |
| 57 |  | 17 of 25, 18 sign | 120,000; 29,000; 60,000 | 0.12078 | 176 | 1,808 | 64; 0 | 3.729; 16; 17 | 946 | 49; 44,746; 1,383 |
| 58 |  | 17 of 25, 21 sign | 117,500; 28,000; 60,000 | 0.09059 | 119 | 1,391 | 64; 0 | 2.975; 14; 18 | 976 | 37; 44,446; 628 |
| 46 |  | 13 of 19; 3 | 120,000; 29,500; 60,000 | 0.14441 | 250 | 2,138 | 64; 0 | 3.802; 17; 19 | 926 | 59; 44,432; 2,939 |
| 47 |  | 13 of 19; 4 | 120,000; 29,000; 55,000 | 0.13647 | 237 | 2,026 | 64; 0 | 3.596; 16; 15 | 948 | 55; 45,043; 2,552 |
| 49 |  | 17 of 25; 5 | 127,500; 30,500; 55,000 | 0.15593 | 238 | 2,304 | 64; 0 | 4.710; 19; 20 | 868 | 63; 44,930; 2,736 |
| 50 |  | 17 of 25, all sign; 5 | 112,500; 27,000; 55,000 | 0.07899 | 70 | 1,233 | 64; 0 | 2.799; 14; 14 | 998 | 32; 44,810; 384 |
| 51 | 87, (1.0, 0.663) | 7 of 10 | 95,000; 23,500; 50,000 | 0.04996 | 116 | 860 | 64; 0.0229 | 0.950; 9; 2 | 1,016 | 21; 43,187; 1,856 |
| 52 |  | 13 of 19 | 100,000; 24,500; 50,000 | 0.06936 | 119 | 1,106 | 64; 0.0227 | 1.837; 11; 6 | 1,008 | 28; 44,968; 2,246 |
| 53 |  | 17 of 17 | 97,500; 24,500; 45,000 | 0.05343 | 69 | 893 | 64; 0.0222 | 1.568; 10; 4 | 1,010 | 22; 44,087; 1,000 |
| 54 |  | 17 of 25 | 107,500; 25,500; 60,000 | 0.07852 | 119 | 1,228 | 64; 0.0226 | 2.395; 13; 10 | 990 | 32; 44,543; 2,402 |
| 55 |  | 17 of 25, all sign | 100,000; 24,500; 45,000 | 0.03692 | 39 | 716 | 64; 0 | 1.312; 10; 3 | 1,010 | 15; 44,681; 353 |
| 56 |  | 17 of 25; 4 | 102,500; 26,000; 50,000 | 0.08654 | 132 | 1,336 | 64; 0.0225 | 2.639; 13; 12 | 984 | 35; 44,885; 3,034 |
| 61 | 87, (0.7, 0.45) | 7 of 10 | 95,000; 23,000; 45,000 | 0.03400 | 79 | 684 | 128; 0.0142 | 0.645; 8; 2 | 1,018 | 14; 44,086; 1,856 |
| 62 |  | 13 of 19 | 97,500; 23,500; 50,000 | 0.04857 | 83 | 846 | 128; 0.0142 | 1.287; 9; 3 | 1,016 | 20; 44,085; 2,246 |
| 63 |  | 17 of 17 | 95,000; 23,000; 50,000 | 0.03769 | 38 | 715 | 128; 0.0138 | 1.106; 9; 3 | 1,018 | 16; 42,762; 1,000 |
| 64 |  | 17 of 25 | 100,000; 24,500; 55,000 | 0.05814 | 88 | 964 | 64; 0.0228 | 1.775; 11; 5 | 1,008 | 24; 43,976; 2,402 |
| 65 |  | 17 of 25, all sign | 95,000; 23,000; 50,000 | 0.02685 | 22 | 620 | 64; 0 | 0.954; 8; 2 | 1,018 | 11; 44,310; 353 |
| 66 |  | 13 of 19; 3 | 97,500; 24,000; 50,000 | 0.05688 | 98 | 946 | 64; 0.0228 | 1.506; 10; 4 | 1,014 | 23; 44,893; 2,939 |
| 67 |  | 17 of 25; 3 | 102,500; 25,000; 55,000 | 0.06800 | 103 | 1,090 | 64; 0.0227 | 2.076; 12; 7 | 1,002 | 28; 44,086; 3,598 |
| 68 |  | 17 of 25; 4 | 102,500; 25,000; 50,000 | 0.06319 | 96 | 1,028 | 64; 0.0227 | 1.929; 11; 6 | 1,002 | 26; 44,119; 3,034 |
| 69 |  | 17 of 25; 5 | 102,500; 25,000; 50,000 | 0.05775 | 87 | 959 | 128; 0.0141 | 1.764; 11; 5 | 1,002 | 24; 43,681; 2,736 |
| 72 | 65, (7.2, 1.475) | 13 of 19 | 125,000; 28,500; 55,000 | 0.13399 | 231 | 1,991 | 64; 0 | 3.532; 16; 14 | 954 | 54; 45,043; 2,246 |
| 74 |  | 17 of 25 | 130,000; 29,500; 60,000 | 0.15498 | 235 | 2,290 | 64; 0 | 4.682; 19; 19 | 902 | 63; 44,657; 2,402 |

**Table 2.** The columns of J, with the size $`h_{\rm g}`$ of a group and the number $`v`$ of the floor. $`B`$ is the least value at which the union bound on a failed key, over all sets of the size, is 1.5%, or 0.5% where more than $`T`$ sign.<sup>[estimated](../code/calc/variants/glaze_sized_rows.py), by importance sampling on the check, with normal coefficients</sup> No step of the proof reads the bar. The lists 44 with 57, 58 and 45; 49 with 50; 54 with 55; and 64 with 65 fail the check with chance 0.03 or less.

| key | $`T`$ of $`N`$; $`h_{\rm g}`$ | instance, deviations | $`\Lambda_{\rm grid}`$ or $`\Lambda_{\rm emb}`$ | draws of the key | budget | price in gates |
|-|-|-|-|-|-|-|
| 65, (5.141, 1.702) | 7 of 10 | on the grid, 5.1405; 1.7007 | −24.6 | −86.2 | 0.99955 | 204.7, at (5.14, 1.70) |
| | 13 of 19; 17 of 25 | on the grid, 5.1409; 1.7017 | −69.9 | −82.2; −77.6 | 0.99947; 0.99953 | the same |
| | 17 of 17 | plain, 5.141; 1.702 | none | −91.7 | | not priced: no reduction from the priced instance reaches integer errors at these widths |
| | 13 of 19; 3 and 4 | continuous errors, 5.141; 1.702 | −92.0; −92.5 | −75.4 | 0.99926; 0.99934 | 204.7, at (5.14, 1.70) |
| | 17 of 25; 5 | the same | −90.1 | −72.4 | 0.99927 | the same |
| 65, (7.2, 1.475) | 13 of 19; 17 of 25 | as in J | −49.4 | −81.9; −78.0 | as in J | 204.6 |
| 87, (1.0, 0.663) | all | as in J and H, with the levelled map | −37.9 or less | −73.2 or less | as there | 242.8 |
| 87, (0.7, 0.45) | all | as in Corollary D2 and H | −11.2 or less | −72.1 or less | as there | 221.8, or 222.1 off the grid |

**Table 3.** Keys and instances. Exponents are base 2 and rounded up.<sup>[computed](../code/calc/variants/glaze_sized_keys.py); prices [estimated](../security/margins.md#instances), and those of ML-DSA-65's own instance are 203.8</sup> At $`(5.141, 1.702)`$ the ends at continuous errors keep $`(5.1404, 1.7004)`$ or more, the map errs by under $`2^{-324}`$, five rounds draw at the figures of a deal, and $`\Lambda_0 \lt 2^{-442}`$. On groups each copy has over 150,000 squared steps at these widths and over 6,000 at the others, and a weighted sum stays under $`2^{55}`$. The pair $`(5.14, 1.70)`$ is priced at 182.1 bits in Core and in Rough, where $`(7.2, 1.47)`$ has 183.4 and 180.6, and ML-DSA-65 181.0. With a quantum sieve the three have 192.6, 193.4 and 191.8. The first three budgets are those of Table 3a.

*Conditions.* A row meets those that section 5 of C lists under J, read at $`Q`$, but for the bound on $`\mathbf{n}_0`$ in (R5), which rows 51 and 65 miss and $`\Lambda'_{\rm s}`$ reads row by row, with $`\mu \le 0.32`$ in the plain form and 0.33 in the tossed one, $`\Lambda_{\rm r} \le 0.005`$ at $`\alpha' = 2^{14}`$, $`2^{-90} \le \varepsilon \le \beta_{\rm r}/200`$, $`T' \le 2T - 1`$, a scale under $`2^{20.9}`$ and products in the score under $`0.12P`$. The score is read modulo $`P`$, so no lemma reads the $`0.11P`$ of section 8 of J. A class on groups meets those of Theorem H, but for the format.

| row | $`Q`$ | margin, nat | $`\mu`$ | $`\omega^2`$ | $`\varepsilon`$; $`p_{\mathcal{B}}`$; $`\Lambda_{\rm r}`$ | $`\varepsilon_{\rm f}`$ | tails | ratios for $`f_1, f_2`$; $`f_3`$ | $`\eta_1`$; $`\eta_2`$; an attempt | loss, bits: plain; tossed | $`G`$ | a key fails |
|-|-|-|-|-|-|-|-|-|-|-|-|-|
| 41 | 46.00 | 0.00242 | 0.319 | 0.02712 | −32.3; −452; 0.0043 | −136.3 | −1,157 | 4.3; 3.1 | −66.5; −45.0; −81.2 | 0.490; 0.491 | 3.0 | 0.015 |
| 42 | 46.81 | 0.00327 | 0.320 | 0.04042 | −40.2; −2,279; 0.0001 | −137.2 | −320 | 5.8; 5.8 | −66.1; −45.3; −81.1 | 0.486; 0.489 | 50.4 | 0.015 |
| 43 | 44.00 | 0.00253 | 0.319 | 0.05514 | −33.8; −1,921; 0.0001 | −134.4 | −424 | 6.5; 4.9 | −66.5; −45.9; −81.2 | 0.485; 0.485 | 3.1 | 0.015 |
| 44 | 47.17 | 0.00371 | 0.320 | 0.04683 | −42.9; −3,640; 0.0001 | −137.4 | −236 | 6.6; 7.5 | −65.9; −44.6; −81.2 | 0.486; 0.493 | 160.5 | 0.015 |
| 45 | 44.00 | 0.00201 | 0.319 | 0.08465 | −44.9; −5,388; 0.0001 | −137.6 | −580 | 6.2; 4.2 | −66.9; −45.7; −81.1 | 0.484; 0.485 | 12.7 | 0.005 |
| 57 | 46.17 | 0.00310 | 0.318 | 0.05597 | −43.9; −5,180; 0.0001 | −137.5 | −305 | 6.5; 6.3 | −66.2; −44.9; −81.1 | 0.483; 0.486 | 65.5 | 0.005 |
| 58 | 44.85 | 0.00238 | 0.320 | 0.06811 | −44.5; −5,314; 0.0001 | −137.5 | −443 | 6.4; 4.9 | −66.6; −45.3; −81.4 | 0.486; 0.487 | 22.7 | 0.005 |
| 46 | 46.81 | 0.00367 | 0.316 | 0.04042 | −42.4; −3,016; 0.0001 | −137.1 | −270 | 5.8; 6.5 | −65.9; −45.3; −80.9 | 0.480; 0.484 | 84.0 | 0.015 |
| 47 | 46.81 | 0.00347 | 0.318 | 0.04042 | −41.9; −2,654; 0.0001 | −137.1 | −292 | 5.8; 6.1 | −66.0; −45.3; −81.1 | 0.483; 0.486 | 65.6 | 0.015 |
| 49 | 47.17 | 0.00395 | 0.319 | 0.04683 | −43.2; −3,712; 0.0001 | −137.5 | −215 | 6.6; 8.0 | −65.8; −44.6; −81.2 | 0.484; 0.495 | 227.4 | 0.015 |
| 50 | 44.00 | 0.00211 | 0.318 | 0.08846 | −45.0; −5,415; 0.0001 | −137.4 | −525 | 6.2; 4.5 | −66.9; −45.7; −81.3 | 0.483; 0.483 | 15.0 | 0.005 |
| 51 | 46.00 | 0.00147 | 0.318 | 0.02197 | −33.0; −881; 0.0038 | −136.4 | −4,805 | 4.3; 1.9 | −67.4; −45.0; −80.3 | 0.489; 0.489 | 1.8 | 0.015 |
| 52 | 46.81 | 0.00189 | 0.313 | 0.03683 | −32.6; −1,092; 0.0039 | −137.2 | −960 | 5.8; 3.3 | −67.0; −45.6; −81.6 | 0.482; 0.483 | 2.2 | 0.015 |
| 53 | 44.00 | 0.00153 | 0.312 | 0.05067 | −31.5; −1,833; 0.0039 | −134.3 | −1,265 | 6.4; 2.8 | −67.4; −46.2; −81.0 | 0.480; 0.481 | 1.9 | 0.015 |
| 54 | 47.17 | 0.00210 | 0.318 | 0.04168 | −32.4; −1,355; 0.0038 | −137.5 | −596 | 6.5; 4.1 | −66.8; −45.3; −81.3 | 0.488; 0.489 | 2.5 | 0.014 |
| 55 | 44.00 | 0.00122 | 0.310 | 0.07083 | −42.5; −4,908; 0.0001 | −137.7 | −2,129 | 6.3; 2.3 | −67.9; −46.2; −80.8 | 0.472; 0.472 | 3.5 | 0.005 |
| 56 | 47.17 | 0.00229 | 0.315 | 0.04584 | −32.3; −1,437; 0.0042 | −137.5 | −508 | 6.5; 4.5 | −66.7; −45.3; −81.4 | 0.484; 0.486 | 2.7 | 0.015 |
| 61 | 46.00 | 0.00117 | 0.318 | 0.02197 | −33.0; −850; 0.0040 | −136.5 | −6,371 | 4.3; 1.4 | −67.9; −45.0; −80.7 | 0.489; 0.489 | 1.5 | 0.015 |
| 62 | 46.81 | 0.00145 | 0.310 | 0.03874 | −33.1; −1,265; 0.0038 | −137.4 | −2,353 | 5.8; 2.4 | −67.5; −45.7; −81.5 | 0.477; 0.478 | 1.8 | 0.014 |
| 63 | 44.00 | 0.00122 | 0.319 | 0.05337 | −31.7; −2,160; 0.0039 | −134.4 | −3,098 | 6.3; 2.0 | −67.9; −46.2; −81.0 | 0.491; 0.491 | 1.5 | 0.014 |
| 64 | 47.17 | 0.00165 | 0.320 | 0.04817 | −33.0; −1,689; 0.0037 | −137.7 | −1,040 | 6.5; 3.2 | −67.2; −45.6; −81.1 | 0.491; 0.492 | 2.0 | 0.015 |
| 65 | 44.00 | 0.00106 | 0.317 | 0.07849 | −32.6; −2,883; 0.0018 | −137.6 | −4,200 | 6.2; 1.8 | −68.4; −46.4; −80.5 | 0.484; 0.484 | 2.5 | 0.005 |
| 66 | 46.81 | 0.00162 | 0.317 | 0.03874 | −32.9; −1,376; 0.0039 | −137.1 | −1,529 | 5.8; 2.7 | −67.2; −45.7; −81.5 | 0.487; 0.487 | 1.9 | 0.015 |
| 67 | 47.17 | 0.00187 | 0.313 | 0.04584 | −32.7; −1,491; 0.0038 | −137.6 | −766 | 6.5; 3.6 | −67.0; −45.5; −81.2 | 0.481; 0.482 | 2.2 | 0.014 |
| 68 | 47.17 | 0.00176 | 0.319 | 0.04584 | −32.7; −1,543; 0.0044 | −137.7 | −880 | 6.5; 3.4 | −67.1; −45.5; −81.3 | 0.490; 0.491 | 2.1 | 0.015 |
| 69 | 47.17 | 0.00164 | 0.313 | 0.04584 | −32.9; −1,700; 0.0041 | −137.6 | −1,055 | 6.5; 3.1 | −67.2; −45.5; −81.3 | 0.481; 0.482 | 2.0 | 0.014 |
| 72 | 46.81 | 0.00341 | 0.316 | 0.03726 | −40.4; −2,349; 0.0001 | −137.1 | −301 | 5.8; 6.0 | −66.0; −45.2; −81.1 | 0.480; 0.483 | 60.7 | 0.015 |
| 74 | 47.17 | 0.00393 | 0.319 | 0.04504 | −43.1; −3,784; 0.0001 | −137.5 | −217 | 6.5; 8.0 | −65.8; −44.5; −80.9 | 0.484; 0.494 | 219.8 | 0.015 |

**Table 4.** The conditions at $`Q_{\rm p} = 2^{44}`$. Exponents are base 2. All exponents but that of $`Q`$, and $`\mu`$, $`\Lambda_{\rm r}`$ and the losses, are rounded up, $`\omega^2`$ is rounded down, and the others go to the nearest digit. $`\mu`$ is that of the plain form, and $`G`$ is read at the $`h`$ with the largest $`G/h`$.<sup>[computed](../code/calc/variants/glaze_sized_rows.py), with controls that fail for the level, the chain, the key check, the slack, the ripple and the layout; the last column estimated</sup> The loss counts all factors and powers beside $`\log_2R`$, at an advantage of $`2^{-192}`$.

The terms over attempts sum to under $`2^{-90.3}`$, heavy draws cost $`2^{-166.4}`$ at $`n_{\rm h} = 32`$, and the added term of the tossed form is under $`2^{-102.7}`$. The roundings pass $`\vartheta`$ with chance under $`2^{-200}`$, the terms $`K \lt -40`$ have mass under $`2^{-1300}`$, the density is at most 2.4 or 6.1, and the sum that keeps $`\delta`$ convex is under $`2^{-34}`$. The draw of $`\mathbf{n}_0`$ costs up to $`2^{-80.9}`$, and samplers, masks, trials and the draws of the key cost under $`2^{-33}`$ nat in all. In the key check the error of a target stays under $`2^{-24.5}`$, each word from step 2 on under $`2^{123}`$, and an entry of a rest that passes under $`2^{20.8}`$. The widths meet condition (R4), $`B + t\varrho`$ stays under 0.18, each $`\sigma_1`$ under 40,700, and a pool has at most 172 ciphertexts and 184 pairs.<sup>[computed](../code/calc/variants/glaze_sized_rows.py)</sup>

## 4. Beyond the count

Theorem 1 holds for any $`Q_{\rm p}`$ with $`Q \le 2^{72}`$. Each part of the loss in Table 4 is either constant or proportional to $`Q_{\rm p}`$, which bounds the loss past $`2^{44}`$ by $`0.495\,Q_{\rm p}/2^{44}`$ bits, on top of $`\log_2R`$, which is 0.03 or so on a dealt key. The level that ML-DSA-65 reaches in gates, 203.8 bits, survives so long as this sum is smaller than the gap to the price in Table 3. The gaps come to 0.9 bit at the widths $`(5.141, 1.702)`$ (in all rows other than 43, whose instance carries no price), 0.8 in rows 72 and 74, 18.0 for the key with widths $`(0.7, 0.45)`$ and 39.0 for the key with widths $`(1.0, 0.663)`$. Rounded down, the numbers of attempts by each party up to which the level holds are $`2^{44.8}`$, $`2^{44.6}`$, $`2^{49.1}`$ and $`2^{50.2}`$. If the price is taken half a bit lower, the two counts on ML-DSA-65 drop beneath the fitted one, to $`2^{43.5}`$ and $`2^{43.0}`$.<sup>estimated, on the prices of Table 3</sup> The number $`n_{\rm h}`$ of Lemma 2 (b) is increased with $`\mu`$. Setting $`n_{\rm h} = 170`$ keeps the term $`(e\mu/n_{\rm h})^{n_{\rm h}}`$ under $`2^{-200}`$ up to the last of these counts. The term $`Q2^{-221}`$ for the pick loops stands under the factor of the loss. With it, this term lies under $`2^{-171}`$ up to the two counts on ML-DSA-65, and under $`2^{-151}`$ and $`2^{-128}`$ up to the other two. From $`2^{52.6}`$ attempts of each party on, $`e^\mu Q2^{-221}`$ passes 1 on every row, and the bound is trivial. The terms over attempts rise from $`2^{-90}`$ proportionally to $`Q_{\rm p}`$. Each doubling of the runs of a key generation adds a bit to $`\log_2R`$. On ML-DSA-65 the level thus survives one run and no more.

A search among many attempts for the cheaters' top scores works with every rule in place. Theorem 1 covers it, at the loss given above. Whether the search reaches this loss beyond the count is open.

## 5. What dropped rules give away

For the tests of Table 1 and most tests of the base on pools and blocks, in both forms, Table 5 shows what a dropped rule concedes. The plays idealise key generation, the engine's coins and tags, and the proofs of scores.

| What shows | Rules, each dropped alone unless the cell joins them |
|-|-|
| attempts over the allowance | one variant, alone and as a pair with the rows of Table 2 (a row of the base runs with no allowance); the approved variant; the variant of an entry†; the records decide the variant, alone on a dealt key and with the version on a generated one; $`a_0`$, $`a_1`$ and $`a_{\max}`$ (beside one copy) from the code; the host starts the first load; later loads leave the integer; one integer for all entries; only the drop of the last entry erases it; nothing from a store† or a parent process†; an integer for each key and for each party; a local word; its number; a word raises one integer; the ceiling $`a_{\max}`$ (beside one copy); no rise at Reveal; the test of (A1), on pools side by side; the charge; $`B`$ from the task; one act at the charge† and at a word†; the charge at the early secret; nothing returns |
| more releases than blocks of the row | $`K_b`$ from the code; one proof, one answer and both wipes at Prove or Fix (of the seed with the directions, and of the other nonces), all four together |
| a release outside the window of the row | level, window and layout from the code; the row of the pool; the window; the own score; the proofs; call secrets open their nodes; the first part; the kept root; positions and coefficients from memory |
| a release off the pick, on a row that is not listed, or on a set that no word for the message names | the pick; the bound digest; the own seed; a listed row; the set of the approval |
| a toss that cheaters choose, or a pool on two lists or two tasks | the own entry; the own roots; both secrets open their commitments; the last echo; the own task (whole pools on two rows or two sets, of which none gets ready) |
| the key, two proofs on a block, or a tree that opens too far | one class; the size of the row; the own nonce; one proof with the wipe of the seed, as a pair; the own positions |
| a forgery | a local word; the approval; its key |
| a stall | the approval of a request; (A0), beside a member that is short; the erasure at a drop of all entries (the next first load keeps the old integer) |

**Table 5.** Moves of a lying coordinator with two cheaters at 3 of 5, on descriptions that it names. Each move works in some play with its rules dropped, and in none under all rules. Attempts count at each honest party, in pools whose first secret left. A play on joined rules needs all of them dropped. † needs a damaged store, a forked process or threads.<sup>[measured](../code/calc/variants/glaze_sized_inputs.py) on a toy</sup>

A word that two processes take goes past the bound of the allowance under all rules if it counts once, and respects that bound if each taking counts, which is how Theorem 1 counts it. Under all rules, 150 random walks of the coordinator, through 1,076 whole pools and 92 releases, turn up no failing claim.<sup>[measured](../code/calc/variants/glaze_sized_inputs.py) on a toy</sup>

## 6. Limits

- Key and pool inherit the limits of J and H: static corruption, classical queries, listed sets that are all checked up front, a veto from key generation, and, for each signer set, a pool that a cheater can burn.
- Rows 43, 53 and 63 take a dealt key only. They have $`N = T = 17`$, where Corollary A2 (c) ends at 16 parties, so a key generation refuses a list that holds one of them.
- Theorem 1 does not cover [the hardened forms](../specs/glaze-joined-forms.md) on these rows, so no process or pool may be cloned or reset. The allowance bounds no copy of a pool.
- The count is a premise (section 2), and the widths $`(5.141, 1.702)`$ are an instance of their own (Table 3).

*Credit.* The count of tosses at each party and these widths are taken from [Glaze on modules](glaze-modules.md#3-what-it-costs), and the widths were priced for [the tilted window](capped-window.md). Lemma 1 follows C. The integer kept in memory is that of [earned responses](rime-earned.md), reversed, and it is a token bucket ([RFC 2697](https://datatracker.ietf.org/doc/html/rfc2697), section 3). Sizing a Rényi bound to a count of queries follows [Bai et al.](../references.md#blrsss18) and [Prest](../references.md#prest17).
