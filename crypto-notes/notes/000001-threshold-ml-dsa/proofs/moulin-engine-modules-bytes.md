# Unaided Moulin over modules: the order of bytes

This file fixes the order of every byte that the engine over modules of unaided Moulin sends, draws and pads, for batches and for blocks, and proves that the security theorems require nothing more of it. The notation of sections 1 to 3 of [the engine over modules](moulin-engine-modules.md) applies throughout, and the starting point is [the appendix on bytes](../specs/moulin-unaided.md#appendix-bytes) of the protocol.

The security proofs presuppose a good deal about bytes. They assume, among other things, that a reply parses into its values in just one way, that a sum of honest fields decodes to the true sum, and that no two secret values draw on the same bytes. The order given here is defined for batches (high digit 5) and [blocks](block-sessions.md) (high digit 3), under either form of Multiply. Section 1 records the five properties of the order that the proofs invoke, and the steps that invoke them. Section 2 defines the order, and section 3 proves that it has all five. Section 4 contains Theorem 1: at these bytes, if all honest hosts of a group adopt this order, the theorems of the engine, of blocks and of their lifts hold without any premise on the bytes of messages or streams. Just two things are left as the model of blocks has them: the rule of centring and the decoding of files, at the low digit 4. Section 5 considers three kinds of departure from the order and what each of them leaks.

The proofs of [the protocol](moulin-unaided.md), of [the engine](moulin-unaided-engine.md), of [the engine over modules](moulin-engine-modules.md) and of [blocks](block-sessions.md) are abbreviated MP, EP, EM and BS, and [the file on lifts](block-sessions-lifts.md) BL. AD, AQ and CP denote the proofs of the protocol [under adaptive corruption](adaptive-moulin-unaided.md), [against quantum queries](adaptive-quantum-moulin-unaided.md) and [under state reset or cloning](resets-moulin-unaided.md); CL is [the lift of the last](resets-lift-moulin-unaided.md), SC [the file on second committees](second-committees.md) and ES [the engine's specification](../specs/moulin-unaided-engine.md). The size of $`S`$ is $`T`$, as in section 4.4 of ES, and $`\mathsf{ex} = \lceil\log_2T\rceil`$. For cloning, substitute *process* for *run*.

## 1. What the proofs read

The *format* of a reply is the list of its vectors, each with a count and a modulus or width.

- **(B1) One reading.** The format of the common part follows from the task, the committees, the side (old or new party) and the earlier links of the digest. The format of the private part follows from these and the own index. On the strings that C3 admits, reading is one to one, also after the wide sum of a cut field is scaled modulo $`\mathsf{Q}_2`$.
- **(B2) One writing.** An honest message is the writing of the values that its step names, each within its range, and each sum of $`T`$ honest fields passes C3 and reads as the true sum.
- **(B3) One purpose.** Each input of $`\mathsf{Hash}`$, $`G`$ and $`\mathsf{PRF}`$ splits in one way into label and parts. Within a run no two values read one secret stream or one stream of a toss, but at the places of (B4). Over all runs, each entry of each matrix of the reference string has inputs of its own under each seed, with one ring and one prime.
- **(B4) One place.** Each coefficient of a drawn value reads bytes of its own, and each coefficient of a padded field has a pad value of its own modulo each prime. Each coefficient of the phases, $`\mathsf{X}`$, $`\mathsf{uk}`$, $`\mathsf{wk}`$, $`\mathsf{rk}`$, $`\mathsf{e}_0, \dots, \mathsf{e}_3`$ and $`\mathsf{e}_6^+`$ has one place in one list. The lists hold what section 2 of EM puts in them, and piece $`\iota`$ is paired with piece $`\iota`$. Each coefficient of list $`k`$ meets two bits of its own in each row of $`\Pi_k`$, and each public sign reads a bit of its own. Each projected value has a weight of its own in each claim on its list, and each opened value one in each lane.
- **(B5) Names.** An input holds these parts, at places that its label fixes, and under `crs` the count of parts. Under a pairwise key: both numbers, the number of the round under `prep` and `online`, and $`\mathsf{sid}`$ or the current digest, so the pad of $`\mathsf{Ko}`$ reads the digest after reply 1 and the pad of carries that after reply 2. Under a secret of ML-KEM: both numbers and $`\mathsf{ctx}`$. A commitment: $`\mathsf{sid}`$, index, name and $`\mathsf{rnd}`$. A toss: $`\mathsf{sid}`$, its number and the total. A draw: $`\mathsf{dk}`$ first. The reference string: the name, then the seed where there is one, numbers and prime. Nonces, coins and weights: the parts of sections 3.1 and 6.3 of the protocol.

| Step of a proof | What it uses | Property |
|-|-|-|
| MP Lemma 2; (F1), (F2) and (F4) of EP; BS Lemma J2; the lemmas on paths in AD, CP, CL and SC | equal digests give equal tasks and common fields; an input serves one purpose | B1, B3, B5 |
| MP Lemma 3 and (F5); steps 6 and 7 of AQ and CL | a read names one session, index and name | B5 |
| AD Lemma 5; steps 1 to 5 of AQ and CL; BL Lemma Q1 | classes by fields of fixed place; an input names a pair with its session, or one ciphertext | B3, B5 |
| EP Lemma 13; BS Theorem B′; step 8 of AQ and CL; BL Lemmas F1, Q2 and K3 | a cell names one $`\mathsf{sid}`$, toss and total, or one seed; public signs have streams of their own | B3, B5 |
| C2; *whole* in EP Definition 1; EP Lemma 11 (c), (d), (f); EM Definition 1M, step 1 of Lemma 12M and the paragraph on free fields; the proof of Theorem C′ | values are functions of the reply, whose length the constants fix | B1 |
| each simulator and reduction; Game 4.7 of EP; BL Table K | the view is a function of the values sent, and clones repeat bytes | B2 |
| MP Lemma 1; EP Lemma 11 (a), (b); BS Lemma J1 | a stream is read once, under a cap on words | B3, B4, B5 |
| MP Lemma 4 and (F3); BS Lemma J3; EM Lemmas 3M and 17M; BL Lemmas F3, Q4 and S2, Theorem S | entries of matrices are independent, and are written and looked up one by one | B3, B5 |
| EP Lemmas 7, 15 and 16; EM Lemmas 8M, 9M and 15M; the writes at a corruption in BL section 2 | draws are independent, value by value | B4 |
| *good* in EM Definition 1M; Lemmas 6M and 14M; steps 2 to 7 of Lemma 12M | which list holds what; the pairing of pieces; independent matrices and weights | B3, B4 |
| MP section 7.1; BS Lemma J5; CP sections 3 and 6; BL Lemma K1 | messages on one input have one form; a pad covers its field value by value, and its input fixes the common parts that the value reads | B1, B4, B5 |

**Table 1.** Each other step of these files, and of the two on carries, reads values, slots and formulas, or inputs of the base, whose parts section 2 keeps (Lemma 3).

## 2. The order

**The base.** [Section 2](../specs/moulin-unaided.md#2-conventions) and the appendix of the protocol stand whole: packing, parts, labels, numbers, tasks, echoes, the order of a message and of a reply, the marked fields of a resharing, and Table 4 with its steps *upload*, *key step*, *products*, *first message* and *answer*. So do the rules on fields in [section 4 of ES](../specs/moulin-unaided-engine.md#4-random-values-and-products), the digits of [its section 4.4](../specs/moulin-unaided-engine.md#44-multiply-by-carries-optional), formed exactly, and the order of openings in its Table 6 with the sentence after it. A block takes its task, program and counts from [section 1 of BS](block-sessions.md#1-the-program-of-a-block), and the part for a file from the paragraph on binding in [its section 5](block-sessions.md#5-the-signing-layer). Only the five steps named above change. No field of theirs is marked, so a new party reads the bytes of the base.

**Inside a value.** Table 2 makes each value one vector of coefficients. This order serves on the wire, in draws, in pads and in lists alike. A first move takes the order of its field, and a mask or response that of its value.

| Value | Order |
|-|-|
| element; value in $`\mathcal{O}_0`$ | 256 coefficients by rising power; 128 coefficients, of $`Z^0, Z^2, \dots, Z^{254}`$ |
| list; matrix | entry after entry; row by row |
| triangle | by $`a`$ and then $`b \ge a`$, so $`\mathsf{y}_{ab}`$ is entry $`64a - a(a-1)/2 + b - a`$ |
| $`\mathsf{wk}`$ in $`\mathsf{Ub}`$ | entry $`(a, b)`$ meets row $`2a + b`$ of $`\mathsf{V}_i`$ |
| $`\mathsf{Uc}`$, $`\mathsf{e}_6`$ | 1,376 rows of 2; entry $`m`$ of $`(\mathsf{sk}, \mathsf{tk}, \mathsf{uk})`$ is digit $`m \bmod 3`$ of element $`\lfloor m/3\rfloor`$ |
| $`\mathsf{Cb}`$, $`\mathsf{Cm}`$, $`\mathsf{cn}`$, $`\mathsf{e}_5`$ | 78 values in $`\mathcal{O}_0`$; coefficient $`c`$ of part $`2e + k`$ is that of $`Z^{2c + k}`$ in element $`e`$; $`\mathsf{ym}_\iota`$ fills the parts $`2\iota - 2`$ and $`2\iota - 1`$ with its values 0 to 127 and 128 to 255, and $`\mathsf{gm}_{\mathsf{c}}`$ is part $`42 + \mathsf{c}`$ |
| an uncut ciphertext or pair $`m`$ | 16,384 *places*; place $`256\iota + c`$ is coefficient $`c`$, or slot $`c`$, of piece $`\iota`$; the cut pair $`64m + \iota`$ joins piece $`\iota`$ of both ciphertexts |
| list 1; 2; 3; 20 | the phases by ciphertext and place; $`\mathsf{sk}`$; $`\mathsf{wk}`$; $`\mathsf{e}_6^+`$ |
| list $`4 + m`$, $`m \lt 8`$ | the columns $`8m`$ to $`8m + 7`$ of $`\mathsf{tk}`$ as a matrix of 64 rows, then those of $`\mathsf{e}_0`$ |
| list $`12 + m`$, $`m \lt 8`$ | the rows $`8m`$ to $`8m + 7`$ of $`\mathsf{uk}`$, then those of $`\mathsf{e}_1`$ |
| list 21 | $`\mathsf{rk}`$ and then $`\mathsf{e}_2`$ for each rank, then $`\mathsf{e}_3`$ |

**Table 2.** Entries, rows, columns and parts count from 0, and lists from 1.

**Fields.** Table 3 lists them in the order of the message. A field modulo $`\mathsf{Q}_\iota`$ is one vector for each prime, by rising subscript, at 50, 34, 34 and 46 bits for $`\mathsf{p}_0`$ to $`\mathsf{p}_3`$. A *wide* field of $`\mathsf{b}`$ bits returns as a sum over the integers in $`\mathsf{b} + \mathsf{ex}`$ bits. A signed value travels plus $`2^{\mathsf{b}-1}`$, and it is read less this offset in a list and less $`T2^{\mathsf{b}-1}`$ in a sum. A listed field returns as the entries of all senders by rank. Each vector is padded with zero bits to a byte.

| Step | Field | Route | Values | Modulus or bits | Bytes sent |
|-|-|-|-|-|-|
| upload | $`\mathsf{Ua}`$ | listed | 6,144 | $`\mathsf{Q}_3`$ | 52,224 |
| | $`\mathsf{ct}_j/\mathsf{p}_0`$, one field for each sample, by $`j = 64m + \iota`$ | summed | 256 each | $`\mathsf{p}_1\mathsf{p}_2\mathsf{p}_3`$ | 3,648 each |
| | $`\mathsf{Ka}`$; $`\mathsf{Kb}`$ | summed | 1,048,576; 1,064,960 | $`\mathsf{Q}_2`$ | 15,466,496; 15,708,160 |
| | $`\mathsf{Ub}`$ | summed | 32,768 | $`\mathsf{Q}_3`$ | 278,528 |
| | $`\mathsf{Uc}`$ | wide | 704,512 | 104 | 9,158,656 |
| | $`\mathsf{Ca}`$; $`\mathsf{Cb}`$; $`\mathsf{Cm}`$ | summed | 16,384; 9,984; 9,984 | $`\mathsf{Q}_3`$; $`\mathsf{Q}_3`$; $`\mathsf{Q}_1`$ | 139,264; 84,864; 204,672 |
| key step | $`\mathsf{Ko}`$ | wide | 532,480 | 75 | 4,992,000 |
| products | product shares | decoded | $`16{,}384n_p`$ | $`2^{\mathsf{bt}}`$ | $`2{,}048\,\mathsf{bt}\,n_p`$ |
| | or, by carries, digits and then padded shares | decoded | $`16{,}384n_p`$; $`n_s`$ | below $`T`$; $`P`$ | as in Table 8 of ES |
| | $`\mathsf{pr}_1, \dots, \mathsf{pr}_{21}`$ | wide, signed | 256 each | $`\mathsf{b}_1`$, 21, 22, 23 (16 times), 27, 23 | 16,896 or 16,928 |
| first message | $`\mathsf{cl}_0, \dots, \mathsf{cl}_{35}`$ | summed | 128 each | $`\mathsf{Q}_1, \mathsf{Q}_2, \mathsf{Q}_3`$ (4 each), $`\mathsf{Q}_1`$ (24) | 85,376 |
| | first moves of $`\mathsf{Ua}`$; $`\mathsf{Ub}`$ | listed; summed | as the fields | $`\mathsf{Q}_3`$ | 52,224; 278,528 |
| | of $`\mathsf{Uc}`$ | wide | 704,512 | 99 | 8,718,336 |
| | of $`\mathsf{Ca}`$; $`\mathsf{Cb}`$ | summed | as the fields | $`\mathsf{Q}_3`$ | 139,264; 84,864 |
| | of $`\mathsf{Ko}`$ | wide | 532,480 | 70 | 4,659,200 |
| | of the 36 claims | summed | 128 each | as the claims | 85,376 |
| answer | $`\mathsf{an}_{\mathsf{rk}}`$; $`\mathsf{an}_{\mathsf{ck}}`$ | listed; wide; both signed | 6,144; 16,384 | 14 | 10,752; 28,672 |

**Table 3.** A semicolon parts two fields. The layout gives $`n_p`$ uncut pairs and $`n_s`$ opened slots. The width $`\mathsf{b}_1`$ is 67 at the high digit 5 and 68 at the high digit 3, in each kind of session.<sup>[computed](../code/calc/moulin/modules_bytes.py)</sup>

The decoded field runs by uncut pair and place. Its common answer is one vector modulo $`P`$ of the opened slots, in this order, ahead of the projections. Its private answer to rank $`r`$ covers the uncut pairs $`\pi \equiv r \pmod T`$, by rising $`\pi`$ and place. It is one vector modulo $`P`$ of their hidden slots, or by carries one list of digits with all 16,384 places of each such pair that has a hidden slot. All other listed, summed and wide fields are common. C3 tests the length of the reply, zero padding, each residue against its modulus, each full word of digits against $`T^{11}`$, and a last word of $`r`$ digits against $`T^r`$.

**Streams.** Names and numbers are those of [Table 7 of BS](block-sessions.md#appendix-names-and-numbers-of-streams), read by the rules of sections 2, 3 and 6.1 of ES on the vectors of Table 2. An entry of a matrix takes 256 residues from one stream for each prime of its modulus: $`\mathsf{Q}_1`$ for ct3 and cm3, $`\mathsf{Q}_2`$ for ka3 and vp3, and $`\mathsf{Q}_3`$ for ae3, w3, ca3 and cb3. Its input under `crs` holds the name, the two numbers and the prime's subscript, each number and the subscript in two bytes. Outside key generation w3 has the seed as one more part after the name, and no other input has a part there. Entry $`\iota`$ of a row of $`\Pi_k`$ meets coefficient $`\iota`$ of list $`k`$. In a claim modulo $`\mathsf{Q}_2`$, value $`256(k - 2) + r`$ of each stream weighs entry $`r`$ of $`\mathsf{pr}_k`$. The pad of $`\mathsf{Ko}`$ gives the triangle modulo $`\mathsf{p}_0`$, then $`\mathsf{p}_1`$, then $`\mathsf{p}_2`$, and the pad of carries follows the opened slots. A lane weighs the opened slots first and then the openings, by round and field.

## 3. The five properties

All lemmas hold on each path up to a collision of $`\mathsf{Hash}`$ on inputs that honest runs hashed, where Game 1 of MP and its forms in the lifts stop.

**Lemma 1.** *(B1) holds. Two honest runs with one digest hold one task, one byte of the key set, one form of Multiply and one list of values in all common fields that both read.*<sup>proof</sup>

*Proof.* *Vectors.* A format fixes the byte at which each vector starts, so it splits a string of the right length in one way. A vector of $`\mathsf{c}`$ words of $`\mathsf{w}`$ bits with zero padding is a number below $`2^{\mathsf{c}\mathsf{w}}`$, and so one list of words. A word is one residue, one integer less a fixed offset, or one expansion in base $`T`$, which the range tests keep to the count of digits. Residues join by the Chinese remainder theorem. The wide sum of a cut field has at most 111 bits, and 2 is a unit modulo $`\mathsf{Q}_2 \gt 2^{111}`$, so scaling keeps values apart.

*Digests.* Each part begins with its length, in a form whose first byte gives its own length, so a string of parts splits in one way. Unwind both chains. The labels name the kind of each link, so both have the same links, with equal parts, down to the input of $`\mathsf{sid}`$. Its first five parts give first part, kind, $`n_a`$, the hash of the committee and $`S`$. Each run hashed a committee that it holds or was told to this value, so both hold one committee and one byte, and C1 asks the same byte of a new committee. Kind and byte give the number of parts before the nonces.

*Formats,* by induction over rounds. Counts and widths in Table 3 read $`T`$, the high digit, the first part and the layout, which follows from kind, $`n_a`$, byte and $`T`$. Fields of the base read the task, the byte and the sizes of the committees, with three exceptions: entry 25 of Table 6 in ES and the loading of a batch or block read the bits of entry 23, and online rounds read the request and the picks. All of these stand in earlier links of the digest, and none reads the own index. So equal bytes give equal values in the next common part. In a resharing the marked fields have counts that task and committees fix, two old parties hashed their own bytes of the rest to one value, and a new party reads nothing of it. The private part holds tags, ML-KEM ciphertexts, dealt values and the private answer above, whose counts follow from task, layout and own index. $`\square`$

**Lemma 2.** *(B2) holds.*<sup>proof; ranges [computed](../code/calc/moulin/modules_bytes.py)</sup>

*Proof.* Residues and product shares are reduced before they leave. A field that is cut at $`\mathsf{t}`$ bits lies below $`2^{118 - \mathsf{t}}`$, since $`\mathsf{Q}_2 + 2^{47} \lt 2^{118}`$, and the cuts 14, 19, 43 and 48 give the widths 104, 99, 75 and 70. A projection leaves after the own E2, so each entry has size at most $`\sqrt{\mathsf{pb}}`$, which is below $`2^{\mathsf{b}-1}`$ for each list. A response leaves after the own E5, and $`\mathsf{b}_z \lt 2^{13}`$. So each word of a wide field lies in $`[0, 2^{\mathsf{b}})`$, and $`T`$ of them sum to less than $`2^{\mathsf{b} + \mathsf{ex}}`$. A digit $`\lfloor T\mathsf{Y}/\mathsf{Q}_1\rfloor`$ with $`\mathsf{Y} \lt \mathsf{Q}_1`$ is below $`T`$. The digits sum to at most $`T(T - 1)`$, so a carry is below $`T`$ too. Padding is zero, so a message holds these values and nothing else. $`\square`$

**Lemma 3.** *(B5) and (B3) hold, also beside runs of the ring form (rows 0 and 1 of BS) on the same oracles.*<sup>proof; streams [computed](../code/calc/variants/block_layout_rows.py)</sup>

*Proof.* Section 2 changes no form of an input. The parts of (B5) are those of sections 2 to 9 of the protocol and of sections 2, 3, 4.2, 4.4, 5.1 and 6.1 of ES. Inputs split as in Lemma 1. Each number fits its two bytes: samples reach 41,471, rows of the escrow 16,383, draws 2,911, streams of tosses 255, dithers 1,903 and parties 256. The count $`n_a`$ and the numbers of attempts lie below 256.

*The reference string.* Table 7 of BS gives each entry its own name and numbers, over all 128 matrices $`\mathsf{V}_i`$ too, and the name fixes ring and primes. The digits 3 and 5 read one entry under one input, in one ring and modulo one prime. Names of the ring form have no digit or the digit 1.

*Within a run.* A draw holds the key $`\mathsf{dk}`$ of its step, and Table 7 gives no two vectors one name and one number. Under one toss the pairs $`(k, k')`$ of projections, public signs, claims and lanes differ. The digests of a run differ: if two links of one chain were equal, unwinding both would set the input of $`\mathsf{sid}`$ beside that of a later link, which is a collision. Equal links of two requests unwind to two labels or to equal lists of attempts, which C12 bars, so these differ too. A label of pads, a name of an echo or commitment, and the step check-rnd serve at most once on one digest for each ordered pair, since each step runs once and each reply moves the digest of its chain, and a name serves once in a session. The labels `encrypt` and `pair` serve once for each ordered pair and `stored` once for each peer, and all other rows of coins have steps and numbers of their own. So no two values read one stream.

*Other forms.* By Lemma 1, $`\mathsf{sid}`$ and each digest fix byte and form, and $`\mathsf{ctx}`$ holds the hash of a committee or a task. So runs on different bytes or forms share no toss, commitment, weight, tag or pad, and their draws stand under keys of their own, which EP Lemma 11 (a) prices. The program lists each entry of each matrix in rows 0, 1 and 3, and the streams that a row or a block renumbers, and finds that no two meet. A session at the digit 5 has fewer ciphertexts, pairs and attempts, and it reads no name that row 3 lacks. $`\square`$

**Lemma 4.** *(B4) holds, and no stream that is read by rejection gives $`2^{24}`$ values or more.*<sup>proof, [computed](../code/calc/moulin/modules_bytes.py)</sup>

*Proof.* Each row of Table 2 is one to one by division with remainder. For the triangle, row $`a`$ has $`64 - a`$ entries, and the rows before it have $`64a - a(a-1)/2`$. A draw reads each stream from the front, coefficient after coefficient, so no byte serves twice. The same holds for pads and weights, whose counts are those of their fields, for the rows of $`\Pi_k`$ (section 6.1 of ES) and for public signs ([section 4 on lines](../specs/signs-on-lines.md#4-the-public-signs)). The rows on lists and pieces repeat sections 1 and 2 of EM. The eight ranges of columns part $`\mathsf{tk}`$ and $`\mathsf{e}_0`$, the eight ranges of rows part $`\mathsf{uk}`$ and $`\mathsf{e}_1`$, the first row of $`\mathsf{X}`$ is list 2, and each other value lies whole in one list. The longest such stream gives the 9,826,968 weights of a lane in a block. $`\square`$

## 4. The theorem

**Theorem 1.** *Let all honest hosts of a group take the order of section 2. Then these hold at their bounds, in both forms of Multiply and with no premise on the bytes of messages or streams:*

- *(a) [Theorem M](moulin-engine-modules.md#4-the-theorem) at the high digit 5, and the reading of Theorem 1 there at this digit and, from Theorem C′, at the byte 0x30;*
- *(b) in row 3, Theorem C′ of BS with the constants of a block in all sessions, as section 2 of EM sets them for the high digit 3, and Theorem 1′;*
- *(c) Theorems F4, F5, Q5, Q6, K4, K5 and S, Corollary F6 and Lemma S3 of BL in row 3, and what BL states for batches at the low digit 0 beside the high digits 3 and 5.*

*At the low digit 4 the rule $`\mathsf{Centre}`$ and the decoding of files stay as item 2 of [the model in BS](block-sessions.md#6-the-bound) takes them.*<sup>proof</sup>

*Proof.* The order is a fixed function of the code, so it is fixed before the game. Table 1 and its caption name the steps that read it, and Lemmas 1 to 4 give what each step uses. No game changes formats, digests or the forms of inputs. In each game a sent value is reduced or has passed an own check (EP Lemma 17 (b), at Game 4.7), which is all that Lemma 2 reads. The places in streams are used where a game first replaces the streams by draws of its own. The lemmas fail only at a collision of $`\mathsf{Hash}`$, which each proof pays once in $`\mathsf{CR}`$. The caps on words are met with the chances in section 4 of EM and Lemma J1 of BS, which ask for streams under $`2^{24}`$ values. [Lemma 3 on forms](engine-carries-forms.md#3-blocks-modules-and-other-forms) reads carries by cut pair and hands them on by uncut pair, as section 2 does. $`\square`$

**Bytes.** Beside ciphertexts and products, the fields of Table 3 sum to the fixed part of 60,244,352 bytes at the digit 5, and 32 more at the digit 3. They return the four columns on modules in [Table 6 of EM](moulin-engine-modules.md#8-costs). In a block at 17 signers a party sends 304.8 MB and receives 270.8 in the mean over ranks, or 271.5 and 269.1 by carries, and a later signature takes 2.19, 2.28 and 2.62 MB at 2, 17 and 67 signers, or 1.95, 2.04 and 2.34.<sup>[computed](../code/calc/moulin/modules_bytes.py)</sup>

## 5. What the rules are for, and limits

In [Table 7 of EM](moulin-engine-modules.md#11-what-dropped-rules-give-away), three kinds of departure from the order appear as attacks. If C1 accepts an $`n_a`$ beyond the caps, the numbers of samples wrap, so that two samples share a vector. Two matrices or two draws under one name, or two pieces on the same places of $`\mathsf{hw}`$, expose a hidden value. A row of $`(\mathsf{uk}, \mathsf{e}_1)`$ that lies in no list lets an entry of $`2^{44}`$ pass, and $`\mathsf{Ko}`$ reveals $`\mathsf{sk}`$; a column of $`(\mathsf{tk}, \mathsf{e}_0)`$ in no list leaks a column of $`\mathsf{uk}`$. The tests on padding and range leave each list of values with exactly one string, so C2 may compare bytes.

- A party that writes or reads any other order has departed from the protocol, and on that ground it [counts as corrupt](../specs/definitions.md#builds-and-counts).
- [A prototype](../code/prototypes/moulin-modules) runs sessions in this order, without carries, sending the bytes that section 4 counts. On a small shape with the true moduli and widths, [the script](../code/calc/moulin/modules_bytes.py) writes and reads the fields that the engine puts in each reply; at the true sizes it checks the orders and counts.
- [Lemma 1 on sizes](moulin-engine-sizes.md#1-sizes-and-steps) brings the order and Lemmas 1 to 4 to rows 2 and 4 of BS. For a group on one byte, [Theorem 2 (g) on key sets](moulin-key-sets.md#2-the-theorems) lifts batches at the bytes 0x51 to 0x53 on this order. The tables of [Glaze's pools](glaze-modules.md) are not covered by this file.
