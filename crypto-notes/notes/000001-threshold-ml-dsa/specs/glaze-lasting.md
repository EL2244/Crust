# Glaze on a lasting engine key: specification

This file specifies Glaze on a lasting engine key for those who implement or adapt [the crate](../code/glaze/lasting): the [late form](../ideas/test-hidden/glaze-lasting-pool.md), which confines its check to the exponential of the attempt that is called, at degree 256 with [merged blocks](#8-the-merged-block), which hold the bits of $`\kappa`$, under both the plain and the [tossed proof](../terms.md#tossed-proof), in which two challenges come from a joint coin toss among the signers rather than from a hash. All $`N`$ parties jointly build one [store](../terms.md#engine-key), in which each party keeps its shares of a lasting engine key, and they do this only once. From then on, each listed set of $`T`$ or more parties derives the coins of [Glaze in its joined form](glaze-joined.md) from this store when the message arrives. [The idea page](../ideas/test-hidden/glaze-lasting-pool.md) explains the construction. [The proof of sessions](../proofs/glaze-lasting-pool.md) and [the proof of the set-up](../proofs/glaze-lasting-pool-setup.md), supplemented by [the step from these calls](../proofs/glaze-lasting-calls.md) and [one closed bound](../proofs/glaze-lasting-bound.md), cover these steps under premises about programs, the actions of hosts, writes and bytes. For a generated key they hold [on several descriptions](../proofs/glaze-lasting-second.md#1-game-and-theorem) too, provided hosts follow three further rules (section 11). The *host* of a party is that of the joined form: the machine that runs it and keeps its records, with all parties and processes that use these records.

## 1. Scope and conventions

The form specified is the *late form* at degree 256, in the early order, with merged blocks, under both the plain and the tossed proof. Keys, rows, nonces, scores, rotations and steering are unchanged from the joined form. A key originates in its deal, in [key generation](glaze-keygen.md) or [on small groups](glaze-groups.md), and is in the plain or the tossed form at level 192. Rows come from these files only. The rows sized for $`2^{44}`$ attempts belong to [a short-life form](glaze-sized-forms.md) and have no place here. The kind of proof depends on the form of the key, and the number of lanes of [Check](#6-the-session), the call testing claims on slots, depends on the proof: $`\ell = 5`$ (plain) or $`\ell = 3`$ (tossed).

"Section J6" points to section 6 of the joined specification, and the conventions of that specification are in force here. Other prefixes work alike: "T2" points to [the tossed form](glaze-tossed.md), "S4" to [the pool of squares](glaze-squares.md), "M3" to [unaided Moulin](moulin-unaided.md) and "E4" to [its engine](moulin-unaided-engine.md). C2 to C7 are the checks given in M10. H_name means the hash of J1 with the label glaze-lasting/name, except where a line states another prefix. M3 to M5 define the rounds, digests, echoes, commitments and tosses, and the pads on openings, on the engine's key step and on check shares. Here these run on the channel keys of J6. The result is that several designs share these keys and labels, contrary to the rule in [the appendix of unaided Moulin](moulin-unaided.md#appendix-bytes). Their inputs are kept apart by sid, which hashes the names of design and task ([Table 2 on calls](../proofs/glaze-lasting-calls.md#4-the-departures)). The masks on a response are the J7 masks, keyed by the pair key itself. All other tags, pads and streams shared by two parties are keyed by a second key of the pair. Where a line gives K, zero or F_name an unprefixed label, that label takes the prefix glaze-lasting/.

```text
pair key'           = 32 bytes of H_pair(pair key)
K(label; a, b; ...) = KMACXOF256 under pair key', with the label as customization, on the string (a, b) of two party numbers in one byte each, and then each part as a string
a draw mod Q        = the low 132 bits of 17 bytes, again at Q or above;   a draw mod P = the low 44 bits of 6 bytes, again at P or above
zero(label; ...)    = for each other member, draws from K(label; lower, higher; ...), added by the lower number and taken off by the higher;
                      mod Q under sample, toward, product, mask-pad and claim-pad, and mod P under hand-pad, lift-pad, coin-pad and difference
tag                 = 32 bytes of K(glaze-lasting/tag; sender, receiver; step (1 byte), context, message);   a handed message is followed by its tag
```

The form adopts the four [readings for a build](../proofs/glaze-lasting-pool.md#options), and its number is shorthand for them. [Upload](#6-the-session) is step 1 of a session and comes after the nonces. Its single stream holds the covers of Check in places reserved for them and named by the group. A refused leaf word is replaced in fixed time by a spare word. That spare is the first word of the stream here and the last there. TurboSHAKE256 (12 rounds) computes nodes, marks, pads of levels, checks of trees, streams of leaves and all strings of section 5.1 under T_name. We take it to be a random oracle, an assumption in its own right, as in [Nunatak on oblivious transfer](nunatak-ot.md#5-extension-and-macs). [K2](#2-parameters-and-arithmetic) states that a matrix formed from $`\mathsf{G}`$ is positive semidefinite. We verify it with a certificate that rejects every matrix that is not semidefinite. One digest cx, computed over the digest vw ([section 9](#9-pool-and-signing)), the group and the claims, is a further input to the lanes, second hash, sums and tag of Check. This digest is subject to the stop on held strings. In tosses A and B of [the set-up](#5-the-set-up), the weights are obtained by hashing the total and the digest after the echo. [The file on calls](../proofs/glaze-lasting-calls.md#4-the-departures) lists the departures from the proofs one by one. On top of the terms of Lemma Q9 (b) and the further $`\mathsf{PRF}`$ below, the step to these calls costs $`Q_h^22^{-513} + Q_h2^{-254}`$ and under $`2^{-22}`$ nat. This assumes four premises about programs, the actions of hosts, writes and bytes. The term $`\mathsf{Pair}`$ of Theorem Q1 grows by one $`\mathsf{PRF}`$ for the second key of a pair. Neither the seeds of chains nor the string behind $`\chi`$ carries a name. In a session the third term of Theorem 5 accounts for this, and in a set-up Lemma T of [the proof of the set-up](../proofs/glaze-lasting-pool-setup.md) does.

## 2. Parameters and arithmetic

| | value |
|-|-|
| $`Q`$; $`P`$ | $`2^{132} - 10{,}239`$; the prime of the engine |
| ring; rank; dealt values | $`\mathbb{Z}[X]/(X^{256} + 1)`$; 32; 8,192 of $`\mathsf{sk}`$, then 135,168 of $`\mathsf{tr}`$ (entries $`(u, v)`$ with $`u \le v`$, by rows) |
| rows; columns; digits | 12 values at the points $`1, \dots, 12`$; 31 at the points $`13, \dots, 43`$; 11 bits |
| bytes of the form | 1, 32, 11 (number, rank, bits of a digit) |
| caps | 16,384 slots, 64 groups, $`4 \le N \le 32`$, $`2^{10}`$ set-ups |
| $`\mathsf{cut}`$; bits of a sample; of an entry of $`\mathsf{z}`$ | 57; 75; 73 |
| $`\mathsf{bt}`$ | $`40 + \lceil\log_2(15\lvert S\rvert + 1)\rceil`$, and one more at two and at four signers |
| $`\mathsf{nz}`$; $`\mathsf{y}`$; $`\mathsf{pm}`$; $`g`$ of Check | $`\mathsf{Chain}(18; 185 \cdot 2^{42})`$; $`(23; 185 \cdot 2^{56})`$; $`(44; 190 \cdot 2^{114})`$; $`(39; 208 \cdot 2^{99})`$ |
| $`\beta_{\rm z}`$; $`b_W`$ of Check (the set-up has its own, in step 8 of section 5) | $`36 \cdot 2^{140}`$; $`2^{114}`$ |
| set-up: $`w`$; $`g`$; lanes; $`e`$; base transfers | $`\mathsf{Chain}(13)`$; $`\mathsf{Chain}(18)`$; 12; 24; 216 |

**Table 1.** The constants, from Table 3 of the proof and from the file on the set-up.

**Residues.** A residue modulo $`Q`$ takes 132 bits in a message, a store or a hash, lowest bit first and packed with no gap. A value of $`Q`$ or more is refused, and unused bits at the end of a list are zero. The point of party $`j`$ is $`j + 1`$.

**Values at the roots.** Put $`\psi = 5^{(Q-1)/512} \bmod Q`$. *Value* $`i \lt 256`$ of an element $`\mathsf{x}`$ is $`\mathsf{x}(\psi^{2\,\mathrm{rev}(i) + 1}) \bmod Q`$, where rev reverses the eight bits of $`i`$. Products modulo $`Q`$ act value by value. Slots, $`\mathsf{Unslot}`$, $`\mathsf{near}`$ and rounding are those of the engine at degree 256, so slot $`\iota`$ is $`\mathsf{x}(\mathsf{rt}^{2\iota + 1}) \bmod P`$ for $`\mathsf{rt} = 7^{(P-1)/512}`$. For weights $`w`$ on slots, the integers $`\phi`$ with $`\mathsf{Lin}(\mathsf{v}) = \langle\phi, \mathsf{v}\rangle`$ are the coefficients of $`\mathsf{Unslot}(w)(1/X)`$, element by element and centred modulo $`P`$.

**Draws.** Each run has one key of draws, and each secret draw has a name and a number that serve once in the run. A chain takes one call of [Gauss](moulin-signing.md#21-discrete-gaussians) for each weight in order, in fixed time.

```text
key of draws     = 64 bytes of H_draw-key(64 secret bytes of the start, sid)
stream(name, k)  = H_draw(key, name, k in 4 bytes);   draws mod P, draws mod Q and bytes are read from it in order
a chain          = the first 256 bytes of stream(name, k) are four seeds of 64 bytes;   value i reads SHAKE256(seed number i mod 4)
a_j              = draws mod Q from H_vector(name of the store, sid, j in 2 bytes):   draw 32 i + u is value i of entry u
row r of G       = words of 4 bytes from stream (0, r) of toss 1, for r < 48
a word x         = skipped if floor(x/2) >= c_733;   else the least s with floor(x/2) < c_s, negated if x is odd
c_0              = floor(2^31 p_0),   c_s = c_(s-1) + floor(2^32 p_s),   with p_s the mass of s under the Gaussian of deviation 128 on the integers
```

The table leaves out 379 of $`2^{31}`$ words, so it raises each mass by a factor below $`1 + 2^{-22.43}`$, under the $`1 + 2^{-22.34}`$ that [the test of shortness](../proofs/glaze-lean.md#2-the-test-of-shortness) allows.<sup>[computed](../code/calc/variants/glaze_lasting_calls.py)</sup>

**K2.** Put $`A = 2^{40}(6 \cdot 2^{28}I - 5\,\mathsf{G}\mathsf{G}^\top)`$. For $`j = 0, \dots, 47`$ form $`d = A_{jj} - 2^{42} - \sum_{k \lt j}L_{jk}^2`$, refuse if $`d \le 0`$, and put $`L_{jj} = \lfloor\sqrt{d}\rfloor`$. For $`i \gt j`$ let $`L_{ij}`$ be $`(A_{ij} - \sum_{k \lt j}L_{ik}L_{jk})/L_{jj}`$ rounded toward zero, and refuse if its size passes $`2^{36}`$. Accept if each diagonal entry of $`A - LL^\top`$ is at least the sum of the sizes of the other entries in its row. Then $`A`$ is a sum of two semidefinite matrices, whatever $`L`$ is. The test gives up less than $`2^{-27}`$ of the bound. An honest matrix fails with chance under $`10^{-6}`$ at 16,384 slots and under $`2^{-3000}`$ at 4,096. At $`n`$ slots the bound is $`e^{-t^2/2}`$ with $`t = \sqrt{1.2 \cdot 16{,}384} - \sqrt{48} - \sqrt{n}`$, the tail of the largest singular value.<sup>[estimated](../code/calc/variants/lasting_honest_rates.py), with entries read as normal values</sup>

**Products.** A share $`\mathsf{x}`$ of a product leaves as $`\lfloor(2^{\mathsf{bt}+1}y + Q)/2Q\rfloor \bmod 2^{\mathsf{bt}}`$ for $`y = \mathsf{x}P^{-1}`$ in $`[0, Q)`$. Decode takes the slots of $`-Q\lfloor(P\cdot\mathsf{sm} + 2^{\mathsf{bt}-1})/2^{\mathsf{bt}}\rfloor`$ for the sums $`\mathsf{sm}`$ modulo $`2^{\mathsf{bt}}`$.

## 3. Trees, rows and columns

**Streams.** Let prefix(x; fields) be the label glaze-lasting/x, filled with zeros to 32 bytes, then the fields, then zeros up to a multiple of 136 bytes. Let T_x(fields; w, s) be TurboSHAKE256 with the domain byte 0x1F on prefix(x; fields), the number $`w`$ in 8 bytes and the string $`s`$. Put name($`c`$, $`l`$, $`i`$) $`= c + 2^8l + 2^{16}i`$. Numbers of parties and the use take one byte each.

**Trees.** A list of trees goes from a *grower* to a *holder*. Its fields tf are a name of 64 bytes, the grower, the holder and the *use*. For columns these are sid of the set-up and the use 0, and for the two runs psid of section 5.1 and the uses 1 and 2. Tree $`c`$ has depth $`\mathsf{b}`$ and nodes of 32 bytes. The root has level 0 and index 0, and *leaf* $`x`$ is the node of level $`\mathsf{b}`$ and index $`x`$. Transfer $`\mathsf{b}c + l - 1`$ serves level $`l`$.

```text
children of node i of level l  = the halves of 64 bytes of T_node(tf; name(c, l, i), node), with the indices 2 i and 2 i + 1
mark of leaf x                 = 64 bytes of T_mark(tf; name(c, b, x), leaf)
message of tree c              = for l = 1..b and side 0, 1:  the XOR of all nodes of level l whose index has this parity,
                                   XOR 32 bytes of T_level-pad(tf; name(c, l, side), string of this side);
                                 the XOR of all marks;   64 bytes of T_tree-check(tf; name(c, b, 0), all marks by rising x)
```

The message has $`64\mathsf{b} + 128`$ bytes. A holder with the choices $`e_1, \dots, e_{\mathsf{b}}`$ has the *digit* $`\Delta_c`$ whose bits from the top are $`1 - e_l`$. Level by level it takes the pad and all known nodes of side $`e_l`$ off the sum of this side, which gives the node beside the path to leaf $`\Delta_c`$. These $`\mathsf{b}`$ nodes are its *path*. It forms the missing mark from the XOR, and it refuses unless the hash of each tree fits. One verdict opens for all trees of a message.

**Residues of a leaf.** A *label* is session-leaf with the fields name of the store, sid, prover and verifier, or setup-leaf with the fields sid, prover and verifier. Leaf $`x`$ of column $`c`$ gives the stream T_label(fields; name($`c`$, $`\mathsf{b}`$, $`x`$), leaf). Each block of 136 bytes holds eight *words* of 132 bits: word $`j`$ is the number in bytes $`16j`$ to $`16j + 15`$, plus $`2^{128}`$ times bits $`4j`$ to $`4j + 3`$ of the number in the last eight bytes. Words count on through the blocks. Word 0 is the *spare*. *Place* $`p`$ has the residue $`r_{x,p}`$ = word $`p + 1`$ if this lies below $`Q`$, and else the spare modulo $`Q`$. On a hidden leaf, $`\kappa`$ places are within $`\kappa^22^{-237}`$ of uniform. The choice runs in fixed time, since a prover can search for a refused word, and the time at the missing leaf would reveal the digit.

```text
prover:    u(c, p) = sum over x of r_(x,p),    tag(c, p) = sum over x of x r_(x,p)
verifier:  key(c, p) = sum over x other than Delta_c of (Delta_c - x) r_(x,p),  plus Delta_c times the difference sent for (c, p)
```

A verifier runs through the nodes of a level in the order index XOR the top bits of its digit, so no address reads the digit.

**Rows and covers.** A *row* is the polynomial of degree below 12 with twelve values at the points 1 to 12. A list of values fills rows in its order, with 0 at spare places. Column $`c \lt 31`$ is the point $`13 + c`$. A row at place $`p`$ sends the 31 differences row($`13 + c`$) $`- u(c, p)`$. A *cover* at place $`p`$ is the polynomial of degree 22 at most with the values $`u(c, p)`$ at the columns 0 to 21 and a given sum over the points 1 to 12. It sends the 9 differences at the columns 22 to 30. So key = digit × value − tag at each column. Each place serves one row or one cover, once.

**The column test.** Weights on the values of rows fill rows $`\mathsf{W}_r`$ in the same way. The prover forms $`\mathsf{R}(c) = \mathsf{M}(c) + \sum_r\mathsf{W}_r(c)\,\mathrm{row}_r(c)`$ for a cover $`\mathsf{M}`$, and the same sum $`\mathsf{t}(c)`$ on its tags. The verifier extends the sent values of $`\mathsf{R}`$ to all columns and forms $`\Delta_c\mathsf{R}(c)`$ less the same sum on its keys. The test passes if the hash of these values is the sent one. For the lists $`\mathsf{t}_1, \mathsf{t}_2, \dots`$ of one message it is 64 bytes of H_sums(context, prover and verifier in one part, each list as 31 packed residues in a part of its own). The step names the context.

## 4. The store and its marks

Let tag_x($`m`$) be 32 bytes of KMACXOF256 under the party's own key, with the label glaze-lasting/x, on the bytes $`m`$. There are $`\rho = 683`$ *lasting rows*, which hold the first 8,192 values of the share. A table lists $`31\rho`$ residues column by column, as one packed list.

```text
store = form (3 bytes: 1, 32, 11), g (64 bytes), party, T and N (one byte each), name, sid, the share (143,360 residues: sk, then tr by rows of the triangle),
        for each partner, rising:  31 roots, the table of tags, 31 digits (2 bytes each), 31 paths (11 nodes each, from the top), the table of keys;
        tag_store(all bytes before it)
marks = list (4 bytes; bit j for party j), tag_marks(name, party (1 byte), list)
```

A store has 15.2 MB at 19 parties and 19.4 MB at 25.<sup>[measured](../benchmarks/designs/glaze-lasting.md)</sup> Roots and tags serve the party as prover toward the partner, and digits, paths and keys as verifier on it.

**Load.** Refuse unless the form is that of the code, $`g`$, party, $`T`$ and $`N`$ are those of the signing key, the length fits, both tags hold, each residue lies below $`Q`$, unused bits are zero and each digit lies below $`2^{11}`$. A store with no list of marks does not load. A load keeps 32 bytes of H_member(g, party and T in one byte each as one part, the N keys by party as one part) for the test at a start. One loaded store serves all sessions, pools and calls of the party, and each step takes it alone.

**Marks.** Each load has a name of its own, which its sessions and its owed write keep, and no other load takes this name while they do. Each step first refuses if its session began on another load, if a write is owed, or if a member of its set is marked. A step with column tests runs them on all partners, sets the bit of each prover that failed, in fixed time, and gives the list to the host, changed or not. From then on a write is *owed*. The host writes the 36 bytes durably, beside fresh ones (section 11), and reports the write. Only then do the verdicts open, and the step goes on or refuses. A crash before the write loses the session, which has sent nothing since the test ([Theorem 3 on marks](../proofs/glaze-lasting-marks.md#3-crashes)).

**Drop.** The host ends each signer, with its pool and calls, and gives up the loaded store. Then it erases the store, and then the marks.

## 5. The set-up

All $`N`$ parties run the set-up once for a key, after key generation, with $`2 \le T \le N`$ and $`4 \le N \le 32`$. Steps are those of [the proof](../proofs/glaze-lasting-pool-setup.md#2-the-steps), with no seeded tags. Party $`j`$ has the index and the point $`j + 1`$. Put $`n = 8{,}192`$, and let $`\mathbf{v}`$ list the $`n`$ coefficients of $`\mathsf{sk}`$ and then the 135,168 of $`\mathsf{tr}`$, by $`a`$ and then by $`b \ge a`$, so $`n_v = 143{,}360`$.

```text
task  = a task of M2 of kind batch: design "glaze/ls", no attempts, committee g, all N indices,
        name H_setup-task(T (1 byte), form (3 bytes), one part with the numbers 256, 132, 10239, 1, 12, 31, 12, 24, 13, 18, 216
        (2 bytes each) and the first factor of b_W in step 8 (8 bytes))
start = 192 bytes of H_setup-start(own key, party (1 byte), task (one part), count (8 bytes), fresh bytes):
        the secret and the string of the coins of M3, and the secret of the draws named below (section 2)
```

The reference seed is that of J6. The draws are named K (number: the holder), w, g, M0 and M (number 0), root (number: the verifier), and base-bit, run-root and run-seed of section 5.1 (number: the partner). The engine is the lattice engine, and the task does not name it (section 11). The listed sets must cover all $`N`$. Each party has one own key and one key for each pair in all its entries, which a dealer must ensure over all $`N`$ (no call of the crates tests it). The own key is secret, since it is the key of both tags.

**Layout.** Ciphertexts 0 to 2 hold the keys of the MAC row and ciphertext 3 its masks: mask $`\iota`$ lies at place $`\iota`$, first one for each coefficient of $`\mathsf{sk}`$ and then the twelve $`\mu_l`$. From ciphertext 4 on, ten ciphertexts hold $`2n`$ sources and then the square masks, in the order of $`\mathsf{tr}`$. Groups of nine follow, four for $`a`$ and five for $`D`$. The pairs of parties $`j \lt h`$ are numbered by $`j`$ and then by $`h`$. Slot $`s \lt 54`$ of pair $`\pi`$ has the number $`54\pi + s`$, whose quotient by 16,384 names the group and whose remainder the slot. Transfer $`t`$ reads slot $`\lfloor t/4\rfloor`$ and ciphertext $`t \bmod 4`$. The pairs of ciphertexts are the three of the MAC row, the ten squares, and for each group the twenty, by $`a`$ and then by $`D`$. The squares of the sources open.

**Program.** With $`s_i`$ the sign of source $`i`$ (C7), coefficient $`\iota`$ of $`\mathsf{sk}`$ is $`(s_\iota + s_{n + \iota})/2`$. Round 4 opens, in this order, each coefficient of $`\mathsf{sk}`$ less its mask, the first key less each later key, by place and coordinate, and each entry of $`\hat{\mathsf{sk}}_a`$ (for $`a = b`$) or $`\hat{\mathsf{sk}}_a + \hat{\mathsf{sk}}_b`$ less its square mask. A hat is the transform of M2 at degree 256. A party forms its share of $`\mathsf{tr}`$ from its shares of the squares.

**Rounds.** A message is the part on the channel of M3 and then the part *beside* it, and so is a reply. What stands beside enters no digest. Rounds 11 to 18 have no part on the channel, and the digest stays $`\mathsf{dg}_2`$, the digest after round 10. Parts for partners stand in rising order. In each other line dg is the digest on which the message is made.

| Round | On the channel | Beside it |
|-|-|-|
| 0 to 9 | nonces; the engine's rounds 1 to 3 with three tosses; the openings; the final check | |
| 10 | $`n_v`$ values modulo $`P`$, summed; two commitments, listed | for each partner a vector modulo $`P`$; the reply is its sum |
| 11 | | for each partner that is not after the dealer, its residues; the reply holds $`n_v`$ sums, or none at $`N = T`$; then links |
| 12 to 18 | | links: the turn of section 5.1, and then step 6, from the holder in round 15 and from the grower in round 18 |
| 19, 21 | the echo toss-4 (toss A), the echo toss-5 (toss B) | |
| 20 | 12 residues, listed; 12 claims; 96 bytes, handed | |
| 22 | the echo key-commit; 23 residues, listed; 96 bytes, handed | |
| 23 | the echo key-open | |

1. *Hand over.* The vector for $`h`$ runs over its pairs by rising partner. It holds the 270 shares of $`D`$ where $`h`$ grows, by slot and coordinate, and else the 216 shares of $`a`$ and the 1,080 of $`aD`$, by transfer and coordinate. To the shares of $`aD`$ the grower adds $`K`$, and each party adds zero(hand-pad; dg, $`h`$ (1 byte)), which runs over these shares alone. A sender $`i`$ adds draws modulo $`P`$ from K(hand-cover; $`i`$, $`h`$; dg). The receiver adds its own vector and takes all covers off.
2. *Lift.* Party $`d`$ deals value $`\iota`$ if $`(d - \iota) \bmod N \lt T`$, and draws one $`w`$ for each, by rising $`\iota`$. The pad is zero(lift-pad; dg). The pieces of tosses 4 and 5 are drawn as in M3.3, in round 1.
3. *Deal.* Party $`j`$ is *after* $`d`$ if $`0 \lt (j - d) \bmod N \lt T`$. Points are draws modulo $`Q`$ from K(point; $`d`$, $`j`$; $`\mathsf{dg}_2`$) and covers from K(deal-cover; $`d`$, $`j`$; $`\mathsf{dg}_2`$), one for each value of $`d`$. The coordinator adds each residue to the sum of its receiver and value.
4. *Base transfers.* As in section 5.1.
5. *Runs.* As in section 5.1.
6. *Trees and rows.* A prover grows 31 trees under sid, prover, verifier and the use 0, on transfers 0 to 340. The streams have 686 places: 683 rows on the share of $`\mathsf{sk}`$, the row of $`Y`$, $`\mathsf{M}_0`$ and $`\mathsf{M}`$. $`\mathsf{M}_0`$ has twelve drawn values at the points. $`\mathsf{M}`$ has 22 drawn values at the first columns and the sum zero(mask-pad; $`\mathsf{dg}_2`$). The messages of the trees come first (25,792 bytes), and then 31 differences for each place (350,889 bytes).
7. *Toss A.* The stream H_toss-a(the digest after the echo, the total) gives 684 draws $`\beta_r`$ and then $`\pmb\omega_l`$, lane by lane. An entry reads four bytes $`x`$, again at $`255(2^{24} + 1)`$ or above, and is $`(x \bmod (2^{24} + 1)) - 2^{23}`$.
8. *Claims.* The polynomial is listed as its values at the first 12 columns. The hash is that of section 3 on dg, handed under the step 20 and the context dg. The pad is zero(claim-pad; dg). The 198 bytes of the claims are read as 36 integers of 44 bits and summed over the integers, and $`W_l`$ is the centred residue of the three sums at the weights 1, $`2^{44}`$ and $`2^{88}`$. Put $`b_W = \lfloor 13{,}254{,}327{,}155{,}855{,}343\,(\lfloor 2^{16}\sqrt{N}\rfloor + 1)/2^{16}\rfloor + N(P + 1)/2 + 14 \cdot 2^{23}\lceil\sqrt{n}\rceil`$.
9. *Toss B.* H_toss-b on the same two parts gives, modulo $`Q`$, twelve $`\chi_l`$, $`\pmb\omega_0`$ and the $`N - T`$ coefficients of a polynomial $`\gamma`$, lowest first, and then twelve $`\chi'_l`$ as three draws modulo $`P`$ each. Put $`c_j = \lambda_j^{[N]}x_j\gamma(x_j)`$.
10. *Tie.* $`\mathsf{R}_j`$ is listed as its values at the first 23 columns, and the hash is handed under the step 22. The check is that of M5, on the one row.
11. *Store.* As in section 4, with the digest after round 23 as the name.

A party sends 37.4 MB and receives 24.3 at 17 of 25, and sends 30.8 and receives 21.2 at 13 of 19.

### 5.1 Links and transfers

This section runs steps 4 and 5 of the set-up for one pair, in *turns* 0 to 7, which are rounds 11 to 18. A party takes one byte here. F_name($`i`$, $`h`$; parts) is K(glaze-lasting/name; $`i`$, $`h`$; parts) of section 1, a round $`r`$ takes one byte in it, and T_name(fields; word, seed) is the stream of section 3. Among $`j \lt h`$ the *holder* is $`j`$ if $`h - j`$ is odd and $`h`$ otherwise, and the other party is the *grower*.

**Links.** A message from $`i`$ to $`h`$ in round $`r`$ is padded and then tagged, on the digest dg on which $`i`$ made it. A round carries one such message at most in each direction, and a message of no bytes is not sent.

```text
psid   = H_pair-sid(sid, (j, h))                                     j < h, two bytes as one part
padded = message xor F_link-pad(i, h; psid, r)
sent   = padded, 32 bytes of F_link-tag(i, h; psid, r, dg, padded)
```

**Base transfers.** Transfer $`t \lt 216`$ reads $`K_t`$ and $`D_{\lfloor t/4\rfloor}`$ at the grower, and $`a_t`$ and $`z_t`$ at the holder. The holder draws 27 bytes, whose bit $`t`$ is $`b_t`$, and sends the 216 residues $`\mathsf{d}_t = b_t - a_t`$. For $`x \in \mathbb{F}_P^5`$ let str($`t`$, $`x`$) be 32 bytes of T_base(psid; $`t`$, the five residues at six bytes each and two zero bytes). The grower's strings are str($`t`$, $`K_t - \mathsf{d}_tD`$) at choice 0 and str($`t`$, $`K_t - \mathsf{d}_tD + D`$) at choice 1, and the holder's is str($`t`$, $`z_t`$) at the choice $`b_t`$.

**Runs.** A run has a *chooser*, which holds both strings of 216 transfers, and a *key holder*, which holds one of each. In run 1 these are the grower and the holder, on the base transfers. In run 2 they change places. Put $`c = 31\mathsf{b}`$. Run 1 gives $`c + 216`$ transfers and run 2 gives $`c`$. A column has $`\rho`$ bits, one for each row: the rows of these transfers, spare rows up to a whole byte, and 160 *masks*. So $`\rho`$ is 720 in run 1 and 504 in run 2. Row $`\nu`$ is bit $`\nu \bmod 8`$ of byte $`\lfloor\nu/8\rfloor`$. Let way hold chooser, key holder and run in three bytes. Bytes are elements of $`\mathbb{F}_2[x]/(x^8 + x^4 + x^3 + x + 1)`$, with bit $`e`$ for $`x^e`$.

1. The chooser draws 27 roots and grows trees of depth 8 as in section 3, under psid, the numbers of chooser and key holder in this order, and the number of the run as the use. Leaf $`x`$ of tree $`\tau`$ has the seed $`s_{\tau,x}`$, 32 bytes of T_run-leaf(psid, way; $`\tau + 2^{16}x`$, leaf), which gives $`G_{\tau,x}`$, the first $`\rho`$ bits of T_run-bits(psid, way; $`\tau + 2^{16}x`$, $`s_{\tau,x}`$). Put $`u_\tau = \bigoplus_xG_{\tau,x}`$, and let $`V_{\tau,e}`$ be the same sum over the $`x`$ whose bit $`e`$ is set. The choices are $`u_0`$. It sends the messages of the trees and the *corrections* $`u_\tau \oplus u_0`$ for $`\tau = 1, \dots, 26`$.
2. The key holder punctures the trees and refuses if one fails its check. The missing leaves are the bytes $`\Delta_\tau`$. It forms $`W_{\tau,e}`$, the sum of $`G_{\tau,x}`$ over the $`x`$ with bit $`e`$ set in $`x \oplus \Delta_\tau`$, and adds correction $`\tau`$ where bit $`e`$ of $`\Delta_\tau`$ is set. Then it sends a drawn seed of 32 bytes.
3. H_run-weights((psid, way), seed) gives 20 bytes $`\chi_\nu`$ for each row before the masks, in order. Mask $`8s + e`$ has $`x^e`$ at place $`s`$ and zero elsewhere. Let $`t_{\nu,\tau}`$ be the byte with bit $`e`$ from row $`\nu`$ of $`V_{\tau,e}`$, and $`q_{\nu,\tau}`$ the same from $`W`$. The chooser sends $`\bar{u} = \sum_\nu u_{0,\nu}\chi_\nu`$ and the 27 sums $`\bar{t}_\tau = \sum_\nu t_{\nu,\tau}\chi_\nu`$, once. The run has ended there.
4. The key holder refuses unless $`\sum_\nu q_{\nu,\tau}\chi_\nu = \bar{t}_\tau + \Delta_\tau\bar{u}`$ for each $`\tau`$. The run has ended there.
5. Let out($`\nu`$, $`y`$) be 32 bytes of T_run-out(psid, way; $`\nu`$, the 27 bytes $`y`$ and five zero bytes). The key holder is the sender of transfer $`\nu`$, with out($`\nu`$, $`q_\nu`$) at choice 0 and out($`\nu`$, $`q_\nu \oplus \Delta`$) at choice 1. The chooser holds out($`\nu`$, $`t_\nu`$) at the choice $`u_{0,\nu}`$. Transfers 0 to $`c - 1`$ serve the trees of step 6 from their sender, and transfers $`c`$ to $`c + 215`$ of run 1 serve run 2.

An end takes transfers only from a run that has ended there, and takes them once. Time and addresses reveal no choice, no $`\mathsf{d}_t`$ and no byte of $`\Delta`$. The check reads all columns and opens one verdict.

| Turn | What comes in | Read as | Source and test | What leaves |
|-|-|-|-|-|
| each | psid, roles, counts, places, way, round, digest | formed | sid, both numbers, the form; each turn once and in order; a refusal ends the run and erases the pair | |
| each | padded bytes | tested | the length of the turn; the tag, with this round and the own digest | |
| 0, holder | $`a`$, $`z`$; bits $`b`$ | formed | step 1; a draw that names the partner | $`\mathsf{d}`$, 1,188 bytes |
| 1, grower | $`K`$, $`D`$; roots | formed | step 1; a draw that names the partner | |
| | $`\mathsf{d}`$ | tested | 216 residues below $`P`$, else free | trees and corrections, 17,280 and 2,340 bytes |
| 2, holder; 5, grower | padded sums, marks and hash | tested | the check of each tree, on the own choices and strings of step 4, or of run 1 after the own answer | |
| | corrections | free | 26 columns; the seed leaves only after them and after the check of the trees | the seed, 32 bytes |
| 3, grower; 6, holder | seed | free | weights formed, with the fixed basis on the masks; one answer, and the masks are erased | the answer, 560 bytes |
| 4, holder; 7, grower | $`\bar{u}`$, 27 sums | tested | each column, on the own seed; no string is formed before the pass | in turn 4 trees and corrections, 17,280 and 1,638 bytes |

**Table 2.** Links and transfers, at $`\mathsf{b} = 11`$.

### 5.2 Inputs of the set-up

Each refusal ends the run and erases it, but for messages that it has formed to send, and no step answers twice. Each reply is first tested for its length, then by C3, C2 and C4. No failure leaves a mark. Table 2 holds the rows of steps 4 and 5.

| Round | What comes in | Read as | Source and test |
|-|-|-|-|
| start | approval: key, $`T`$, $`N`$, form; count | trusted | the caller, who ends each older run and holds no store for the key; the count is below $`2^{10}`$ |
| | key name, own key, pair keys, party | formed | a loaded key of the form (1, 192) or (4, 192), with the name, row and form of its group, whose $`N`$ keys are not zero and differ; name, $`T`$ and $`N`$ equal those of the approval |
| | layout, constants, reference string | formed | the code; the string holds what the engine reads, tested again in rounds 0 to 8 |
| | task | formed | the coordinator's bytes must be equal |
| | 64 bytes | trusted | fresh; refused if all zero; they enter start, which gives the coins of M3, which the pieces of tosses 4 and 5 and the commitment to the check share also read, and the secret of all other draws of steps 1 to 11, among them those that section 5 names (K, w, g, M0, M, root, base-bit, run-root, run-seed), each under its own name and number and a key that hashes sid |
| 0 | nonces | tested | one for each member, the own at the own place; sid hashes task and nonces |
| 1 to 9 | all fields | as the base | sections 4 to 6 of the engine, with its checks E1 to E7, and M3, with C7 on the squares of the sources; round 10 leaves only after the last echo |
| 10 | roles, places, dealers, pads, covers | formed | layout, $`T`$, $`N`$; pair keys, on the digest after round 9 |
| | $`\mathbf{o}`$ | free | $`n_v`$ residues below $`P`$; it enters the digest |
| | commitments | tested | two for each member, the own at the own place; they enter the digest |
| | sums of $`a`$, $`z`$, $`D`$ | free | count formed, residues below $`P`$ |
| 11 | points, covers | formed | pair keys, on $`\mathsf{dg}_2`$; the label names the kind, the numbers dealer and receiver |
| | sums | free | count formed, residues below $`Q`$ |
| 11 to 18 | messages on links | tested | lengths formed; the tags of all partners, on round and $`\mathsf{dg}_2`$, before any is read |
| 15, 18 | sums of levels, marks and hash | tested | 31 trees of the form's depth; the check of section 3, on transfers of a run that has ended here |
| | differences | free | count formed, residues below $`Q`$, under the tag of the link |
| | names of trees, label of leaves, $`Y`$, $`\mathsf{M}_0`$, $`\mathsf{M}`$ | formed | sid, prover, verifier; one set of rows toward all verifiers, drawn once; the sum of $`\mathsf{M}`$ is a pad from pair keys, on $`\mathsf{dg}_2`$ |
| 19, 21 | openings | tested | echo on the digest; the own at the own place; C5; the own opens only with all trees and rows in hand (19), or after all tests of round 20 (21) |
| | weights; the pad on the claims | formed | the digest after the echo and the total; pair keys, on the digest after round 19 |
| 20 | polynomials | tested | 12 residues below $`Q`$ each, the own at the own place; they enter the digest |
| | hashes | tested | the tags of all partners, on dg; then the column test on all columns of all partners, with one verdict |
| | sums of claims | tested | 36 integers in their bits; each $`W_l`$ within $`b_W`$; they enter the digest |
| 22 | $`\mathsf{R}_j`$, hashes | tested | 23 residues each, else as in round 20; then the sum over all $`N`$ |
| | $`\lambda_j^{[N]}`$, $`c_j`$, weights of rows | formed | all $`N`$ points; tosses A and B |
| 22, 23 | commitments and openings of check shares | as the base | C4 on both echoes, C5 and C6, on the own $`W_l`$ and $`\chi'_l`$; the own opens only after all tests of round 22 |
| end | name | formed | the last digest; the host writes as section 11 says, and all else is erased |
| coordinator | key name, $`T`$, $`N`$, form | trusted | its caller; it holds no secret |
| | messages | free | it tests sender, length and ranges, then lists, sums and hands on |

**Table 3.** The set-up.

## 6. The session

A task fixes the set $`S`$ with $`s = \lvert S\rvert`$ members, $`n`$ slots, the slots whose squares open, $`g`$ groups and $`\ell`$ lanes. Upload refuses unless $`n`$ is a multiple of 256 from 256 to 16,384, $`g \le 64`$, $`\ell`$ is 5 or 3, and $`T \le s \le 32`$. Rounds, digest, echoes and tosses are those of [unaided Moulin's channels](moulin-unaided.md#3-channels), and section 9 lays the steps below into rounds. Each step up to Multiply runs once and in order, and a refused step ends the session. A *place* counts the members of $`S`$ from 0, and $`\lambda_j`$ is the weight at 0 of member $`j`$ on the points $`j' + 1`$, $`j' \in S`$, modulo $`Q`$. Below, $`\mathsf{x}_i`$ and $`\mathsf{t}_i`$ are the parts on $`\mathsf{sk}`$ and on $`\mathsf{tr}`$ of the party's own stored share. Step 6 reads $`\mathsf{t}_i`$ as a symmetric matrix, so a stored entry off the diagonal counts twice.

**Handed messages.** The residues of a message are packed as one list, and its tag (section 1) follows. A party tests the tags of all handed messages of a reply, then their ranges, and only then reads a digit.

**Places.** The fresh values toward member $`h`$ are $`\mathsf{y}`$ (48), and then for each group $`Y + \zeta`$ and $`\zeta'`$ ($`\ell`$ each). They fill $`\rho = \lceil(48 + 2\ell g)/12\rceil`$ rows, with 0 at spare places. The stream of a leaf under the label of the session (section 3) has $`\rho + 1 + 2g`$ places: the rows, the cover of the early test, and two covers for each group. The share zero(toward; sid), modulo $`Q`$, has $`s(1 + 2\ell g)`$ values: for each place $`h`$ in turn the pad $`\mathsf{pe}_h`$ of the early test, and then $`\zeta`$ and $`\zeta'`$ of each group.

```text
1 Upload, on the digest dg after the nonces
  ax   = lambda_i <a_j, x_i> for j < n/256, one ring element each;   slot 256 j + e of the task is slot e of element j, and coefficients count alike;   pad = zero(sample; sid), n values mod Q;   nz_j = draw (nz, j), 256 values
  sa   = ax + nz + pad in [0, Q);   res = (sa mod 2^57) - 2^56;   ph = nz - res;   the shares of the slots are slots(ph)
  y    = draw (y, 0), 48 values;   Y = near(draw (g, group), 0), l values for each group
  send floor(sa / 2^57): n integers of 75 bits, summed
  hand, step 1, context dg: 31 differences for each row, then the 9 of the cover with the sum pe_h
  on the reply: each sum lies below s 2^75;   ct = 2^57 sum + s 2^56;   rest = ct - ax - ph mod Q;   tags, ranges, keys
3 Project, on toss 1
  K2 on G;   z_i = y + G ph;   refuse unless -2^72 <= z_i < 2^72;   send z_i + 2^72: 48 integers of 73 bits, summed
  on the reply: z = sum - s 2^72;   K3: |z - z_i|^2 <= (s - 1) 36 2^140
5 Early test, on toss 2 and the digest dg after it
  chi  = 48 draws mod Q from cSHAKE256 (glaze-lasting/early) on the first 64 bytes of stream (0, 0) of the toss
  W    = the rows of weights on x of -<chi, G <a, x>>;   W' = the four rows of chi, on the rows of y
  R    = cover + lambda_i sum W row + sum W' row;   the like sum of tags
  hand, step 5, context dg: R at the first 23 columns, then the hash of the sums on dg (64 bytes)
  on the reply: no mark in S, tags, ranges, all column tests, the write of marks;   then no test has failed, and
  K4: sum_j total(R_j) + pe_i = <chi, z - z_i> - <G^T chi, rest>
6 Multiply, on the same digest dg
  hw_j = draw (hm, j), 256 values mod P, and 0 at opened slots;   pm_j = draw (pm, j)
  pf   = lambda_i a_j^T t_i a_j - 2 ct_j ax_j - ph_j^2 + near(pm_j, ph_j^2 + Unslot(hw_j)) + zero(product; dg), and ct_j^2 at place 0
  send pf / P rounded to bt bits (section 2): n values, summed mod 2^bt
  the coordinator decodes, returns the opened slots to all and hidden slot u to place u mod s, both in rising order
  the share of a square is -256 hw, plus the returned value at a hidden slot that came to this place
```

The value rest equals $`\mathsf{ct} - \mathsf{ct}^{(i)} + \mathsf{pad}^{(i)}`$ of the proof. The program tests C7 (section 7).

**Check** takes an unspent group $`\gamma`$, claims and a digest vw, and the signer calls it after the last round of the program. A refusal of Check frees no group that it has spent and changes nothing else in the session, and the signer ends the pool on a refusal in the messages or the verdict. A claim is a list of slots with factors, and a value. The group is spent before anything leaves.

```text
cx     = H_check(vw, group in 1 byte, claims);   a claim: count of terms (2 bytes), each slot (2) and factor (6), the value (6)
lanes  = cSHAKE256 (glaze-lasting/lanes) on cx: for each lane one draw mod P for each claim, then beta (l draws mod Q)
w_l, t_l = the weighted sums of the claims;   phi_l = the functional of w_l;   Lin_l(v) = <phi_l, v>
omega  = Y + zeta + beta zeta' - Lin(ax), with beta zeta' the product modulo X^l - X - 4, lowest coefficient first
covers = the two places of the group, each with the sum 0
xi, xi' = 2 l draws mod Q from H_second(cx, prover and verifier in 2 bytes, omega and the 18 differences, packed)
R_e    = cover e + the sum over l of xi_(e,l) times the opening of omega_l on lasting and fresh rows
hand, step 12, context cx: omega, 9 + 9 differences, R_0 and R_1 at the first 22 columns, one hash on cx of both sums
on the messages: no mark in S, tags, ranges;   R_e has the sum <xi_e, omega>;   all column tests, the write of marks
lw     = sum_j omega_j + zeta_i + beta zeta'_i + Lin(rest), centred, on the own pads toward i
K9     : no column test has failed;   |lw_l| <= (s - 1) 2^114;   lw_l + <w_l, own shares of slots> = t_l mod P
```

A party sends $`75n/8`$ bytes of samples, $`\lceil 16.5(31\rho + 9)\rceil + 32`$ of differences to each partner, 438 for $`\mathsf{z}`$, 476 to each partner in the early test, $`n\,\mathsf{bt}/8`$ for products, and 1,202 ($`\ell = 5`$) or 1,169 ($`\ell = 3`$) to each partner in a Check. The covers of a group are places of the one stream, so no tree grows twice in a session. A prover erases their values and tags in the act that forms $`\omega`$, and a verifier its keys on them after the column tests of the call.

## 7. Layout, program and lanes

All arithmetic of this section is modulo $`P`$, on slots and on their squares. A pool has $`B`$ blocks of $`K_b`$ attempts and $`g`$ groups. Attempt $`k`$ of block $`b`$ has the coin $`bK_b + k`$. The row gives $`K_b`$, the chain $`n`$, the comb and far, and the caller approves $`B`$, $`g`$ and the flag $`x_{\rm t}`$ of the tree.

**Layout.** A coin has the $`n_{\rm s} = n + d`$ sources and the $`n_{\rm m} = m`$ square masks of [the pool of squares](glaze-squares.md#2-values-of-a-coin) at $`x_{\rm c} = x_{\rm l} = x_{\rm h} = 0`$. Put $`n_{\rm q} = n_{\rm s} + n_{\rm m}`$ and $`n_7 = \lfloor n_{\rm m}/2\rfloor`$. Slots are numbered from 0 and filled in this order.

```text
for each coin:              its n_s sources, its n_m masks, u
for each block:             mu_0 .. mu_3
for each group, each of its five lanes:   sp_0 .. sp_(n_q - 1), u'
empty slots up to a multiple of 256
refuse unless:  B >= 1;   1 <= g <= 64;   4 <= n <= 23;   the comb has 128 or 64 points;   at most 16384 slots hold a value;   n_7 <= n_s
```

Only the squares of sources open, by rising slot. Spare slot $`\iota`$ has the weight $`w_\iota = 7`$ for $`\iota \lt n_7`$, and 1 otherwise.

**Program.** A party refuses unless each opened square is not zero and has a root (C7). Rounds 1 to $`R`$ are those of [section 4 there](glaze-squares.md#4-the-program), with no Cross. The least member of $`S`$ holds the constant 1, and the others hold 0. Two things are added.
- Round 1 opens, after the values of all coins, the spare sum $`\mathsf{ss} = \sum_\iota w_\iota\mathsf{sp}_\iota^2 - u'`$ of each lane, by group and lane.
- Round $`R + 1`$ opens $`\hat{E} = E - u`$ for each coin, and nothing else.

So a coin opens $`n_{\rm m} + 1`$ values $`t_0, \dots, t_{n_{\rm m}}`$ in the order of its masks, with $`\hat{E}`$ last. The *formula* of $`t_j`$ is what the program forms when each source, each mask, $`u`$, the constant 1 and each square of a mask stand as unknowns, and all factors are read from the opened values as they came. Write $`f_j(x)`$ for the factor of the unknown $`x`$ in it.

**Lanes.** A call names a coin, a group and the view $`V_1`$ (section 9). Let $`a_0, \dots, a_{n_{\rm q} - 1}`$ be the sources and then the masks of the coin, and let $`q_s`$ be the opened square of source $`s`$. A *word* is the low 44 bits of six bytes, low byte first, and it is skipped unless it lies below $`P`$.

```text
lane l = 0 .. 4 reads H_lane(V1, l in one byte):   psi_0 .. psi_(n_m), one word each;   then omega_s for each source, where a word 0 is skipped too
g_j   = sum over i of psi_i f_i(square of mask j);   if more than n_7 of the g_j have no root, multiply all psi_i and g_j by 7
pl    = the masks whose g_j has no root take the spare slots 0, 1, ..., rising;   then the sources and then the other masks take the next ones, rising
sc_s  = omega_s for a source;   for mask j the root below P/2 of g_j / w_pl  (0 has the root 0)
df_s  = sc_s a_s - sp_pl(s), on the spare slots of this lane;   the list runs by lane and then by s, 5 n_q values
F(x)  = sum over i of psi_i f_i(x);   C = sum psi_i t_i + sum over sources of w_pl(s) omega_s^2 q_s - F(1)
```

**Claims.** A claim is a list of terms, each a slot and a factor, and a value. The $`5n_{\rm q} + 9`$ claims have this order, and no term is left out where its factor is 0. Here df are the returned sums, $`b`$ is the block of the coin, and $`l`$ is the sum of all shares of the link.

```text
by lane and s:   (a_s, sc_s), (sp_pl(s), -1)                                            value df_s
j = 0 .. 3:      (mu_(b,j), 1), (u, lambda'_j)                                          value l_j
by lane:         (a_s, -F(a_s)) by s, (u, -F(u)), (sp_pl(s), -2 w_pl(s) df_s) by s, (u', -1)    value ss - C + sum w_pl(s) df_s^2
```

A false form or wire of the program passes all checks of a run. In blocks of 200 attempts with the tree, with one false form 910 of 1,200 coins lie under ln 2 in place of 601, with one false wire 544 reach 3 ln 2 in place of 142, and all 6 signatures pass.<sup>measured: [form](../code/experiments/attacks-glaze/variants/lasting-false-form.toml), [wire](../code/experiments/attacks-glaze/variants/lasting-false-wire.toml)</sup> So a build tests its program as [section 5 there](glaze-squares.md#5-what-a-build-and-its-caller-must-ensure) asks, with and without the tree.

## 8. The merged block

A block holds the bits of $`\kappa`$, so there is no key block, no $`\nu`$ and no tie. The argument is that of J5, or of T2 under the tossed proof, with the counts below. Tree, degree test of a plain block, positions of a plain proof, block digest, coins and points keep their labels, since a context holds sid.

| | width $`w`$ | rows | degree of a row; of $`Q_k`$ | columns; of a layer | $`d_0`$ | leaves | positions | tests | bits of work |
|-|-|-|-|-|-|-|-|-|-|
| plain | 25 | 84 | 29; 82 | 105; 35 | 55 | $`2^{14}`$ | 21 | 17 | 8, 14 |
| tossed | 26 | 81 | 30; 85 | 102; 34 | 44 | $`2^{13}`$ | 11 | 12 | 8 |

Both layouts have three layers, 5 points and 5 combinations. A row takes its values at $`1, \dots, w`$ and five random values after them. A column holds $`w + 5`$ coefficients, and a mask takes four columns, the last of them 22 rows down (tossed: 23).

| Entries | Values | Kind |
|-|-|-|
| 0 to 127 | $`\hat\kappa`$ | held |
| 338 to 594; 262, 130; 263; 264 to 267 | $`\mathbf{a}`$; $`j`$, $`j'`$; $`\tilde{E}_a`$; $`\tilde\mu_b`$ | masked, in the leaf, in this order |
| 268 to 337 | $`\mathsf{y}`$ | masked, before the matrix of the test |
| 131 to 258; 128, 129, 259, 260, 261 | $`\hat\phi`$; $`\varsigma`$, $`r`$, $`f'`$, $`n_1`$, top | masked, after the test, in this order |
| 595 to 809 | the nine groups of J5, in its order | bits |
| 810 to 2,095 | 16 bits of $`\kappa_0 + 29{,}524`$ in $`[0, 59{,}048]`$, then 10 bits of $`\kappa_t + 364`$ in $`[0, 728]`$ for $`t = 1, \dots, 127`$ | held |

**Places.** Put $`g = 6w - 131`$. Entry $`e`$ lies at place $`e + g`$ if $`131 \le e \lt 262`$, at $`e - 131`$ if $`262 \le e \lt 262 + g`$, and else at $`e`$. Place $`i`$ lies in row i // w and column i mod w, so the two factors of a product lie six rows apart. The places from 2,096 on are spare: held, uniform and in no constraint.

```text
draws from the coins of J5:  27 bytes for the 215 bit masks;   Fp for the entries 128 to 594, in order;   Fp for each spare place (4, tossed 10);
      w + 5 coefficients of the blind;   5 values for each row;   83 (86) coefficients for each mask, less the mean of its values at 1..w on the constant;
      the overlaps, mask by mask;   21 (11) values for each of the 90 (93) rows of the layers;   17 (12) masks of 56 (45) coefficients
salt of leaf a = 32 bytes of H_leaf-salt(str ctx, str seed, str(a in 8 bytes));   leaf digest = H48_leaf(str ctx, a in 8 bytes, salt, el(264 values))
Constraints, in the order of their coefficients
 0..354      those of J5                                          355       o - E - C + m0 r n1 + m1 r^2 = [slack] - slack
 356..359    mu_j + lambda'_j E = l_j                             360..429  y_j + (G a)_j = z_j
 430..557    kappa^_j = k_0 + sum over t = 1..127 of k_t (zeta_j^t - zeta_j^(256 - t)),   with k_0 = [bits] - 29,524 and k_t = [bits] - 364
 558..1843   u^2 = u at each bit of kappa, in the order of the entries
Proof:  steps 1 to 7 of J5 (tossed: 1 to 6), in both kinds on the transcript glaze-lasting/proof;   step 1 tests all ranges, those of kappa too, and the link;
        step 2 takes lambda once (four elements), and no upsilon or tie;   the trials read H_trials;   weights have degree w - 1
plain wire:   root 48 bytes | test 952 | leaf 264 | salt 32 bytes | masked y 70 | z + 2^25 in 26 bits each | later 133 | 215 bits | Q 5 x 82 | counter 32 bits
              | values 5 x 100 | masked values 315 | counter 32 bits | columns 21 x 75 | nodes, at most 200             23,547 bytes and the nodes
tossed:  gamma of (i, b) = 12 rows of 93 values Fp from H_coefficients(str early, str ctx(i, b));   m = H48_first(str ctx, block digest, binding, first part)
 positions of member j = the first eleven distinct words among 64 words of 13 bits, lowest bits first, in 104 bytes of
                         H_positions(sid, b in 4 bytes, V of section 9, all call secrets as one part, j in 2 bytes), sorted
 first part:   leaf 264 | salt | masked y 70 | z | later 133 | 215 bits | Q 5 x 85 | counter | values 5 x 97 | masked values 165      8,772 bytes
 second part:  test 540 | columns 11 x 78 | nodes, at most 104                                                   7,689 bytes and the nodes
```

A plain proof has one unused bit, its last, and a first part has five. They must be zero. Both sides refuse a statement outside the bounds of J5. A verifier makes the tests of J5 or T2, reads a proof on the layout of its own task only, and always forms all 1,844 constraints. A proof has 32.4 kB in the mean, and 21.1 kB in two parts.<sup>[computed](../code/calc/variants/lasting_late_prices.py)</sup>

## 9. Pool and signing

A pool is one session with $`B`$ blocks and $`g`$ groups. The caller approves the set, $`B`$, $`g`$ and the tree, and gives each start a count as in J6. In the lines below g is the count of groups inside the list of sizes, and else the name of the key. In this list n is the chain, d the count of bits in the index of the comb (7 or 6), tree the flag $`x_{\rm t}`$ and l the count $`\ell`$ of lanes of Check.

```text
refuse unless:  the key has the form (1, 192) or (4, 192), and name, row and form of its group, whose g and sn the request names;
                the set is that of the key, with T to 32 members;   section 7 gives a layout;   the N keys of the party are not zero and differ;   kappa lies in the range of section 8;
                the store was loaded under g, the party, T and these N keys, and has the name and form of the request;   no write is owed and no member is marked;   the coordinator's task is the own one
task    = design "glaze/lp", kind batch, attempts 0, committee g, signers (each party + 1), no reference seed,
          name H_pool-task(B, K_b, g, n, d, tree, l in 4 bytes each (one part), far (8 bytes), sn, name of the store, form (3 bytes))
start   = H_pool-coins(hedge(16, task followed by the count (8 bytes), 64 fresh bytes)):  64 and 64 bytes, the secret and the string of the coins of M3, 64 for List, 64 for the draws of section 2
draws   = H_list(the 64 bytes, sid, party):  the secret of Toss (32), the early secret (32), B seeds of blocks (32 each)
shares  = the shares of u_0, u_1, ... and then of mu_(0,0), ..., mu_(B-1,3), plus zero(glaze-lasting/coin-pad; sid):  E~_a and mu~_b
List    = B nodes as in J6 (T3 in the tossed form), on the blocks and leaves of section 8, and the commitment of J6 to the secret      48 B + 64 bytes
Roots   = B roots and the commitment of T3 to the early secret                                                                      48 B + 64 bytes
toss    = that of J6, on the digest after List;   early = that of T3, on the digest after Roots;   each secret must open its commitment
lambda'_a = four draws below(P) of H_link(toss, a in 4 bytes);   rotations and shifts as in J3
```

| Round | Fields, in order | Tossed form |
|-|-|-|
| 0 | nonces | |
| 1 | commitments to two tosses, List, samples, differences | Roots in place of List |
| 2 | echo toss-1 on the opening (64) and the secret of Toss (32) | the early secret |
| 3 | $`\mathsf{z}`$ | List comes first |
| 4 | echo toss-2 on the opening | and the secret of Toss |
| 5 | the early test | |
| 6 | products, after the write of marks | |
| 7 to $`7 + R`$ | openings | |

**Table 4.** The rounds of a pool. A party refuses a sid equal to that of its last pool. The pool is *ready* at the reply to the last round, and dg is the digest after it. A refused reply ends the pool. A reply names no round. One that comes when none is due, while a write is owed or a verdict waits, or that comes with another load, changes nothing.

Heads and the steps Commit, Reveal and Score are those of J7. The states are those of J7 with weighed after proved, or those of T4 in the tossed form. The three steps run once the toss seed stands, so the request for Commit may travel with the reply to round 2, or to round 4 in the tossed form. Each step first tests that no write is owed, that no member is marked and that no verdict of this pool waits. A mark ends the pool. The caller may retire a block once the toss seed stands, since List reads the block's seed, and not while a verdict waits.

```text
Reveal:   content = H_content(sid, toss, b, the set, mu, bound)                Score:   o_k = E~_a + the dithered score
Prove, or Fix (the request of J7, then the group in 2 bytes):   the pool is ready, the group lies in the task and was not called;   take block and group in one act
          the tests of J7, with the window on E^_a + all scores;   l = mu~_b + lambda'_a E~_a;   V1 = H_first-view(content, dg, k, group (2 bytes), the packed scores)
          binding = H_statement(content, dg, party, k, ctilde_k, the five values (o, l) in 28 bytes, the row's record)
          df = the own shares of section 7, plus zero(glaze-lasting/difference; V1)
          Prove sends l, df, path, proof;   Fix sends l, m, df;   wipe seed, cap, directions, E~ and mu~ of the block, radii and the other nonces, also at a failure that spends the block;   such a failure, here or later, wipes the called nonce too;   Fix keeps for Open what T4 keeps
Weigh(all l, sums of df):   the own l at the own place;   V2 = H_second-view(V1, all l as sent, an empty part, the sums as sent);   send Check(group, claims, V2)
Call toss(all l, all m, sums of df):   the own l and m at the own place;   V = H_second-view(V1, all l, all m, the sums);   send call secret and half, as in T4
Open(all secrets and halves):   each pair, the own too, opens its kept node;   positions by section 8, and stop if a member has fewer than eleven;   vw = H_tossed-lanes(sid, b, V, all secrets as one part)
          send Check(group, claims, vw), path and both parts;   wipe the committed block, as at each failure after Fix that spends it
Answer(the messages of Check from the other members, rising;   then proofs as in J7):   the tests of Check, the write of marks, K9;
          each proof holds as in J7 or T4, on the own content, dg and view;   label = H_label(V2 or V);   masks and response as in J7
```

At Prove and Fix a request of another form, for a pool that is not ready or for a called group changes nothing. At later steps so does a request for a block in another state. After these tests a step takes the state, so a failure spends block and group. A refusal in the messages or the verdict of Check ends the pool. The coordinator sums df, hands each message of Check to its receiver, and calls the first attempt of least steering score among those in the window. It opens no block for a set of another size than the row's, and calls no attempt of a block outside the pool.

| Step | Coordinator to party | Party to coordinator |
|-|-|-|
| Prove; Fix | that of J7, plus 2 | $`22 + \mathrm{db} + 48d + \pi`$; $`70 + \mathrm{db}`$ |
| Weigh; Call toss | $`12 + 22T' + \mathrm{db}`$; $`12 + 70T' + \mathrm{db}`$ | $`(T' - 1)\mathrm{kb}`$; 80 |
| Open | $`12 + 80T'`$ | $`(T' - 1)\mathrm{kb} + 48d + \pi`$ |
| Answer | $`12 + (T' - 1)\mathrm{kb} + (T - 1)(2 + 48d + \pi)`$ | $`640\ell_{\rm z}`$ |

**Table 5.** Lengths in bytes, with $`\mathrm{db} = \lceil 27.5n_{\rm q}\rceil`$, $`d`$ the depth of J7, $`\mathrm{kb}`$ the length of a message of Check and $`\ell_{\rm z}`$ the polynomials of a response. If the first block signs, a first signature takes $`R + 11`$ rounds, and one more in the tossed form.

## 10. Inputs of sessions and signing

The words are those of [the tables of inputs](definitions.md). Section 4 gives load and drop, and section 5.2 the set-up. The coordinator keeps no secret, and each of its replies stands below.

### Table: the session

Each refusal up to Multiply ends the session at the party, but for the replies that Table 4 lets change nothing, and section 9 says what a refusal of Check ends. On each reply C3, C2 and C4 of the channel come first. Each step that reads the store tests that it is the load on which the session began, that no write of marks is owed and that no member of $`S`$ is marked.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| 1 | $`S`$, slots, opened slots, $`g`$, $`\ell`$ | formed | from the task; the caps of section 6; the party of the store is a member |
| | $`\lambda_j`$, $`\mathsf{a}_j`$, pads, labels, places | formed | $`S`$; the store's name and sid; pair keys on sid; $`g`$ and $`\ell`$ |
| | $`\mathsf{nz}`$, $`\mathsf{y}`$, the draws $`g`$ behind $`Y`$, and later $`\mathsf{hw}`$, $`\mathsf{pm}`$ | formed | the key of draws, which hashes 64 secret bytes of the start and sid; one stream for each name and number |
| | sums of samples | free | $`n`$ integers below $`s2^{75}`$; they enter the digest |
| | differences | tested | one message from each partner, under its tag on step 1 and the digest after the nonces; $`31\rho + 9`$ residues below $`Q`$, else free; kept as keys |
| 3 | toss 1 | tested | section 9; it opens only after the step before has passed; $`\mathsf{G}`$ formed, K2; the own $`\mathsf{z}`$ leaves if it fits |
| | $`\mathsf{z}`$ | tested | 48 integers in their bits; K3; it enters the digest |
| 5 | toss 2 | tested | section 9; it opens only after K3; $`\chi`$ and all weights formed; the cover opens once |
| | $`\mathsf{R}_j`$, hash | tested | one message from each partner, under its tag on step 5 and the digest after the toss; 23 residues below $`Q`$; the column test of each partner, also after a failure; the write of marks; then K4 on the kept $`\mathsf{z}`$, rest and the own pad |
| 6 | $`\mathsf{ct}`$, pad | formed | kept; the digest after toss 2; the message leaves only after the write and K4 |
| | opened squares | tested | count from the layout; below $`P`$; they enter the digest; C7 in the program |
| | hidden slots | free | count from layout and place; below $`P`$ |
| Check | group | picked | by the signer, after the last round of the program; unspent by the session's own record, and spent in the act that forms $`\omega`$ |
| | claims, vw | formed | by the signer (section 9); each slot lies below $`n`$ |
| | lanes, $`\beta`$, $`\xi`$, $`\xi'`$, places of covers | formed | the two hashes, for each prover; the group |
| | $`\omega_j`$, differences, two $`\mathsf{R}`$, hash | tested | one message from each partner, under its tag on step 12 and the own cx; $`\ell + 62`$ residues below $`Q`$; the column test on both openings of each partner; the write of marks; then K9; the call that sent on this cx serves once |

### Table: pool and signing

Rows with (T) hold under the tossed proof, and rows with (P) under the plain one. All state of these steps lies in memory and ends with the pool.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| start | request: set, $`B`$, $`g`$, tree; count; 64 bytes | trusted | the caller; the count is new, and the bytes are fresh and not all zero |
| | key, group, row, kind of proof, $`\ell`$, pair keys | formed | the loaded key and its group; the tests of section 9, that on the form among them |
| | store, form | formed | the loaded store; it was loaded under g, the party, $`T`$ and the $`N`$ keys of this key; the request names it; all later steps take this load |
| | task | formed | the coordinator's task must be equal |
| 0 | nonces | tested | one for each member, the own at the own place; sid hashes task and nonces, and differs from that of the last pool |
| 1 | $`\tilde{E}`$, $`\tilde\mu`$, seeds, secrets | formed | own shares with pads on sid; the stream on the bytes of the start and sid |
| | commitments to tosses; entries of List, or of Roots (T) | tested | one for each member, the own at the own place; they enter the digest beside the sums of samples, and are kept |
| 2, 4 | openings, secrets | tested | the echo on the own digest; C5 on each opening; each secret opens the commitment in its kept entry; the own ones leave only after all tests of the round before |
| | toss seed, early seed (T) | formed | g, sn, the digest under the echo, all secrets |
| 3 (T) | entries of List | tested | as in round 1, beside $`\mathsf{z}`$; the own one is formed on the early seed |
| 7 on | sums of openings | free | counts from the layout; below $`P`$; they enter the digest; the own shares leave under the pad $`\mathsf{zs}_i(\texttt{prep}, \iota, \mathsf{dg})`$ of M4, with $`\iota`$ the round of Table 4 |
| each step of a block | head | picked | the pool of this signer, a block of it, in the state of the step; the load of the pool, no write owed, no verdict that waits, no member marked |
| Commit, Score | all other inputs | as the base | J7, once the seed stands; 32 fresh bytes |
| Reveal | approval; bound | trusted; free | the application's record, for this key and set; the content is formed with sid |
| Prove (P), Fix (T) | $`k`$, group | picked | a ready pool; $`k`$ inside the block; a group of the task that was not called; block and group are taken in one act |
| | padded sum, path, seeds, scores | as the base | J7, with the own seed and score at the own place |
| | 32 bytes | trusted | fresh and not all zero; read through the hedge at step 4, on ctx and the whole request |
| | $`\hat{E}_a`$, dg, opened values, $`V_1`$, lanes, $`l`$, pads | formed | memory; the window on $`\hat{E}_a`$ plus all scores |
| Weigh (P), Call toss (T) | shares of the link; strings $`m`$ (T) | tested | one for each member, the own at the own place; those of the $`T - 1`$ members before the party by their proofs at Answer, the others free and under the label |
| | sums df | free | $`5n_{\rm q}`$ residues below $`P`$; they enter the view and the claims |
| | view, claims, group | formed | memory of the step before; all three kinds; each single share is hashed; the call secret leaves only after the view is kept |
| Open (T) | call secrets, halves | tested | each pair, the own too, opens its kept node; vw and positions are formed from them and the kept view |
| Answer | messages of Check | as the base | the table above; a refusal ends the pool |
| | proofs | tested | only after Check has accepted; from the $`T - 1`$ members before the party; on own content, dg, $`k`$, $`\tilde{c}`$, scores, shares and kept node; (T) on the string in the view, the kept root and half, the early seed and positions from memory; the layout is that of the own kind |
| | label, masks | formed | the view; pair keys |
| load | store, marks | trusted | the own disk; the tests of section 4; then the list is written anew, durably, before any step or caller reads it |
| after column tests | report of the write | trusted | the host, for the owed list of this load, after a durable write |
| retire, end, drop | a word of the caller | trusted | by public values and marks; sections 4 and 9 |
| start | family; count of attempts (T) | trusted | the caller; Table 5a of the proof; T5, before round 2 |
| restart | key, file, kept pass and all else that [Table A on pools of squares](../proofs/glaze-small-pool.md#3-the-layouts) lists after a restart; store, marks, counts of starts, set-ups and attempts, stops | as the base; trusted | the own disk, never an older copy; a new disk takes counts and stops from a place that outlasts the disk (section 11, and [section 11 of Glaze](glaze.md#11-what-the-caller-must-ensure)); no pool or set-up comes back |
| coordinator | group, store's name, form, request, message | trusted | its caller |
| | all replies | free | it tests lengths and ranges before it joins them, and a signature leaves only if it meets the verifier's equation |
| report (section 11) | at a party, the string of a reader; the name | free; formed | the name of the own store, after its durable write; the party answers each string with it, on an authentic channel |
| | at the reader, names of stores | tested | one name from all $`N`$ parties, each on an authentic channel and in answer to its own fresh string |
| verifier, outsider | public key; message, signature | as the base | J3 and FIPS 204; a key with no other family is used only after the reports and the trial of section 11 |

## 11. What the host must ensure

Sections J8 and T5 hold, except for their rules on key blocks and quartets, and so do the duties of [key generation](glaze-keygen.md#5-what-the-caller-must-ensure) and of [keys on groups](glaze-groups.md#6-what-the-caller-must-ensure). The duties below add to them. [A sample host](../code/glaze/lasting/support/host.rs) meets the duties on disk, counts and order, except for what depends on how the disk is run. It does not compare names of stores, run a trial pool, count attempts (T5; a key that runs pools on the store alone needs no such count while each party starts at most $`2^{55}`$ pools and set-ups over all records of its description, by [the closed bound](../proofs/glaze-lasting-bound.md#6-counts)), keep stops or share its count. It keeps its counts on one disk. Its caller therefore also keeps both counts in a place that outlasts the disk, raises each above that of the sample host before a start that it counts, and passes both at each opening, where the sample host raises lower counts to them. Its file of counts and its file with the number of openings each carry a digest, as [the definitions](definitions.md#stores) ask, and it refuses a count lower than one seen in the same opening. A damaged file bars the opening until the operator removes the folder and passes the kept counts, which loses the store. Each host does the same, since beside a stuck or chosen source a count that falls inside an opening repeats a start.

- *Each party lies in a listed set,* since the set-up needs all $`N`$, and a party takes its pair keys from a loaded key. All entries of a party hold the same $`N`$ keys.

- *Seeds and places.* The long-term seeds behind a generated key may serve several descriptions of versions 1 to 3, in both forms, and nothing else, so none of their keys serves a deal. [The proof on second committees](../proofs/glaze-lasting-second.md#1-game-and-theorem) covers this for static corruption, classical queries, fresh bytes and whole writes, if hosts keep its rules (H1) to (H3) on names, one place and own keys, and each doubling of the runs of key generation over these descriptions costs up to a bit. The bounds for quantum queries, crashes and chosen bytes take one description. One description also serves erasure, since a read of a seed opens the recorded runs on all its lists. All set-ups, loads and pools of one party under one key use one place for store, marks and counts, under one lock.

- *The lattice engine.* A set-up runs on the engine of E4 and on no other build of it. The crate admits another only under a feature for tests.
- *One store for a key.* No set-up starts while a store stands, a start ends each older run, and both tests are made again at the write. The marks are durable before the store is written, so no store stands without them, and the store is written durably too. Set-up, loaded store and drop hold one lock, one at a time. The last write with its tests is one call, and a failed write or erasure ends the set-up or the drop. If a start finds no store, no earlier store shows once its count is raised. A load finds a store whole or not at all, and a store lasts once its write, or the list of a load on it, is reported. Times and ends of writes and erasures, and what a load or a start finds, read no byte of list or store ([the duties on disks](../proofs/glaze-lasting-marks.md#3-crashes)).
- *The count of set-ups* is raised on disk before each start, outlasts each drop of the store or of the signing key and each loss of its name, and stays under $`2^{10}`$. On a new disk it comes from a place that outlasts the disk, as the count of starts does ([section 11 of Glaze](glaze.md#11-what-the-caller-must-ensure)).
- *One list of marks.* One process holds a store, under a lock that no loss of a file can void, as the proofs on [crashes](../proofs/glaze-lasting-marks.md#3-crashes) and [second committees](../proofs/glaze-lasting-second.md#1-game-and-theorem) ask, and all its signers pass through one loaded value, one call at a time. After each step that tests columns the host writes the list durably, changed or not, and sends nothing before. Neither the time of a write of the list, at a load too, nor its failure may show a verdict. The bytes repeat after a pass, so a disk that skips or merges writes of equal bytes can end a pass sooner, or fail on new bytes alone. Then a crash between the two times, or the stop after the failure, makes a bet on a digit free. On a disk that fails on new bytes alone all nine digits show, if the count still rises elsewhere, and with the bytes that the sample host puts before the list the load fails there and no bet runs.<sup>[measured](../code/experiments/attacks-glaze/tests/lasting_coin.rs)</sup> So the host writes bytes beside the list that no other write shares, in the same block of the disk. The sample hosts put 32 in front of it: the number of the opening of the folder, which a durable write raises before any write of the list, the number of the write in it, and 16 fresh bytes. The numbers hold on a stuck or chosen source while the folder is neither restored nor damaged, and the fresh bytes hold in a restored folder while the source is sound. A count written with the list alone would repeat after a crash in the write. [Corollary 4 on marks](../proofs/glaze-lasting-marks.md#3-crashes) proves what each part bears. The host drops these bytes, which bear no tag, before it loads the list. The rest of this duty rests on how the disk is run, so no sample host meets it alone and no test covers it. Each write of the list is atomic: a crash or a failure in it leaves the old list or the new one, since a torn list does not load and the store is then lost. After a failed write the host stops. At a load it reads the list under the lock, with no other load alive, and writes the tested list anew and durably before any step or caller reads it, since a sync after a failed one can pass on bytes that never reached the disk. The code's load owes this write, so it refuses each step and shows no mark until the host reports it.
- *Nothing rolls back.* No backup, copy or snapshot takes the place of marks or counts. A lock and a synced file do not show a rollback, so this rests on how the disk is run. A partner that is no longer marked tests digits again. At 17 of 25 and the cap on set-ups, two [losses of the list](../proofs/glaze-lasting-marks.md#2-lost-marks) raise the guess of digits from $`2^{-81.8}`$ to $`2^{-76.0}`$, and eight raise it to $`2^{-67.2}`$ and the term of a run by 3.5 bits. About 9,200 losses show nine digits to one cheater, or 6,100 to the first of 16, and these [open the way](../proofs/glaze-lasting-marks.md#4-from-lost-marks-to-the-key) to the engine key and the signing key. In a run, 8,558 restores gave the nine digits of a pair.<sup>[measured](../code/experiments/attacks-glaze/tests/lasting_marks.rs)</sup>
- *The store stays secret and unchanged,* in memory too. It stays secret after a drop for as long as recordings matter, since $`T`$ stores of one set-up disclose the secret of the coins even once dropped (section 12). The sample host writes it in the clear, so it does not meet this duty alone. No one but the host writes store, marks, counts or the number of openings ([Stores](definitions.md#stores)). No test reads the own share after the load. With a fault in the loaded share, the holder's tests pass and it sends its products, and a partner that follows the steps refuses at the early test with no mark, in 16 of 16 runs.<sup>[measured](../code/experiments/attacks-glaze/variants/lasting-fault.toml)</sup>
- *A drop* first ends each pool and call on the store, then erases the store and then the marks. On a disk this is a best effort. An erasure that does not last counts as a restore in [Corollary 4 on marks](../proofs/glaze-lasting-marks.md#3-crashes): one loss of the list, stores counted by the starts of set-ups, and the term on tags there. The choice reads public values and the marks only.
- *A drop, move or refresh of the signing key* first ends each open run that can write a store, in all processes, and then drops the store. The caller starts no such run on the old keys, also after a restart, until this act has ended or is given up. The sample host does not see the act.
- *The public key of a key with no other family is used* only after all $`N`$ hold a store of one name and a trial pool has signed on it. Each party reports this name after its durable write, on an authentic channel, and no word of the coordinator serves. A report on a dropped store can be relayed again, so each report answers a fresh string of its reader, and after it a party drops on no word or silence of the coordinator. So where a run leaves a store at some parties only and one of them has reported it, to any reader, the next set-up waits for a drop by its caller, and no step of this file shows this caller that others hold no store. A member's word that it holds none can be a cheater's, and drops on it can end a key in use: at 7 of 10 a set signs without the cheater, and after the drops the cheater stops all set-ups up to the cap.<sup>[measured](../code/experiments/attacks-glaze/variants/lasting-stops.toml)</sup> The trial signs one fixed string, which each party forms itself and no application takes as a message (for a generated key that of key generation). A signature names no store, so the trial runs through a relay that the group trusts.
- *Pools of the joined form* may run under this key, before or beside the store, by [Table 5a of the proof](../proofs/glaze-lasting-pool.md#options). Then the caller approves the family of each pool, and one count of starts, one count of attempts (T5) and one list of stops serve all families.
- *Nothing is resumed.* A restart ends each set-up and pool.
- *Acts read public values.* Each choice of the host but its bytes, with its time, follows a rule on public values, approvals and reported marks alone ([premise (P2)](../proofs/glaze-lasting-calls.md#1-model-and-theorem)). Such are a start with its request and count, the load and the reference string of a call, making or giving up a load, Keys, Install, a new signer, the taking of a pool, the report of a write or of the name of a store, a call to resume, the approval at Reveal, the last write of a set-up, a retirement, an end, a restart, a drop of the store, and a drop, move or refresh of the signing key. The report of a write names no list.
- *Fresh bytes.* One secret hides all coins. The bound bears known, chosen or repeated bytes of starts and calls while the own key stays secret, no start repeats task, count and bytes, and the bytes beside the marks stay new ([proof](../proofs/glaze-lasting-repeats.md#2-chosen-bytes)). So the host lets no start come twice and copies no live process, in a set-up too. A party whose start repeats or whose process is copied [counts as corrupt](../proofs/glaze-lasting-repeats.md#5-containment-and-guards), so beside $`T - 1`$ cheaters no bound bears even one such event. Long-term seeds, a dealer's draws and the other draws with no hedge need a sound source. One repeat of a start in a set-up gives a corrupt partner, beside a coordinator that replays the others, the party's whole share of the engine key.<sup>[measured](../code/experiments/attacks-glaze/tests/lasting_rows.rs), at 2 of 4</sup> If the coordinator and all other signers of a pool cheat, one repeat or one copy gives all 8,192 entries of the share in a pool with 32 samples on coins, and 24 starts do in pools of four samples.<sup>[measured](../code/experiments/attacks-glaze/tests/lasting_pool.rs), at 5 of 5</sup> Beside good signers repeats give the coordinator exact equations on the share ([proof](../proofs/glaze-lasting-repeats.md#4-attacks)). The test on the last sid stops only an immediate repeat.

## 12. Limits, costs and test vectors

*Limits,* starting with the worst. [The proof](../proofs/glaze-lasting-pool.md#9-rules-and-limits) gives the reasons.

- All coins sit behind one secret. $`T`$ stores of one set-up disclose it, even stores that were dropped. For $`N \gt T`$, so do $`T - 1`$ stores with a recording of the set-up and the pair keys of one more party, which outlast a drop of its store ([proof](../proofs/glaze-lasting-pool-setup.md#6-rules-and-limits)). When $`T - 1`$ cheaters take part, other things disclose it as well:
  - [one to six repeats](../proofs/glaze-lasting-repeats.md#1-the-answer) of one party's bytes and count in a set-up or a large pool (measured under *Fresh bytes* in section 11);
  - as many clones of a live process;
  - faults in single words of a loaded share.

  At 5 of 5, with $`T - 1`$ cheaters present, 16 such faults in the loaded share of $`\mathsf{sk}`$ disclosed all of the engine key, and ten disclosed no element of it.<sup>[measured](../code/experiments/attacks-glaze/variants/lasting-fault.out)</sup> Combined with recordings, the secret leads to the signing key. At 5 of 5 with $`T - 1`$ cheaters, a forgery came after 73,000 recorded releases, and with no share the figure is about $`2^{20.8}`$. At 17 of 25 the figures are $`2^{24.6}`$ when 16 cheaters take part and about $`2^{29}`$ when no share is held.<sup>[measured, scaled](../code/calc/security/attacks-glaze-lasting-known-coins.py)</sup>

- No mark may roll back. A fault in the tags of an honest prover marks that prover permanently at each verifier served by the faulty tags. A fault in its share or in its own weight does so at all verifiers.<sup>measured at 5 of 5: [share](../code/experiments/attacks-glaze/variants/lasting-faults.out), [weight](../code/experiments/attacks-glaze/variants/lasting-two-builds.out)</sup> A fault in a verifier's key, digit, node of a path or weight marks the prover only at that verifier, and does so after a restart too.<sup>[measured](../code/experiments/attacks-glaze/variants/lasting-faults.toml), at 5 of 5 on dealt stores</sup> Builds that differ in a formed value such as a table, a weight or an order can mark each other, as the tags on messages are still valid. In each of the three cases, the party on the other build and its four partners mark each other at the early test.<sup>[measured](../code/experiments/attacks-glaze/variants/lasting-two-builds.toml)</sup> Within this form, the only way back for a marked party is a new set-up among all $`N`$.

- Without all $`N`$ there is no set-up. One cheater, or the coordinator acting without help, can stop each run until the cap of $`2^{10}`$ ends use of the key in this form. On the lattice engine with the sample hosts, a silent party at 7 of 10 and the coordinator at 5 of 5 drive all counts up to 1,024 with nothing stored. After 1,023 stops an honest run still stores.<sup>[measured](../code/experiments/attacks-glaze/variants/lasting-stops.toml)</sup> Each can also hold a veto by giving false points or sums on $`\mathsf{tr}`$, which go untested in the set-up. On row 148 at 7 of 10 all parties store, each pool breaks off at C7 with no mark, and the set signs once the liar puts the products right.<sup>measured: [coordinator](../code/experiments/attacks-glaze/variants/lasting-veto.toml), [dealer](../code/experiments/attacks-glaze/variants/lasting-veto-dealer.toml)</sup> The trial pool of section 11 can miss this when its set holds the cheater, when this coordinator runs it (where the group's trust in the relay is misplaced), or when the errors are tailored to its set. All three ways sign. With tailored errors, 1 of 120 sets (coordinator) or 8 of 120 (dealer) end up with the true value.<sup>measured: [coordinator](../code/experiments/attacks-glaze/variants/lasting-veto.toml), [dealer](../code/experiments/attacks-glaze/variants/lasting-veto-dealer.toml)</sup> A new set-up passes only once all honest parties have dropped their stores (section 11). Any start before then uses up one count toward the cap. In short, where no other family serves the key, a veto, a mark or the cap can end a key that is in use. A lost store can do the same unless [an anchor](../proofs/glaze-lasting-anchor.md) refills it. The anchor also makes joins possible. The form itself offers neither refresh nor move.

- Through calls that fail, a coordinator can consume blocks and groups, and a failed Check ends the pool. One false call consumes its block and its group, and one false difference ends the pool at all five parties without leaving a mark.<sup>[measured](../code/experiments/attacks-glaze/variants/lasting-stops.toml)</sup> The only party named is a prover whose column test fails, and it is named only to its verifier ([Proposition 7 on marks](../proofs/glaze-lasting-marks.md#5-what-a-mark-names)).
- [The checks built into the engine](moulin-unaided-engine.md#7-checks-and-rules) abort about 0.5% of honest set-ups at 25 parties,<sup>[computed](../code/calc/moulin/engine_layouts.py)</sup> and each of these aborts consumes a start. Over its 143,360 values, the lift in an honest set-up wraps modulo $`P`$ with probability about $`2^{-171}`$ at $`T = 17`$ and $`2^{-84}`$ at $`T = 32`$. A Chernoff bound on the table of Gauss caps these at $`2^{-165}`$ and $`2^{-79}`$.<sup>[computed](../code/calc/variants/lasting_lift_wrap.py)</sup> The code allows $`T`$ as large as 32, while the rows reach 17.
- Since a pool can hold no more than 16,384 slots, row 213 gets none and row 212 needs repeated pools.
- Adaptive corruption costs [a guess](../proofs/glaze-lasting-adaptive.md) of 21.0 bits at 17 of 25.<sup>estimated</sup> For one store and one run of key generation, the bound then keeps ML-DSA-65's level in gates for 13 corrupt parties and approvers (11 at 13 of 19, and on row 211 only for a fixed set). A coordinator can force the stores or the runs to double, and each doubling takes a bit off the level.<sup>[estimated](../code/calc/variants/glaze_lasting_adaptive.py)</sup> Long-term seeds common to several descriptions fall under [the proof on second committees](../proofs/glaze-lasting-second.md#1-game-and-theorem), subject to the duty on seeds and places of section 11, with about a bit given up each time the protected keys double.<sup>[estimated](../code/calc/variants/glaze_lasting_second.py)</sup> For quantum queries these steps have [a bound](../proofs/glaze-lasting-quantum-steps.md#2-the-theorems) that is trivial from about $`2^{126}`$ queries in $`2^{64}`$ layers. With one store the bound trails this level by about 45 bits over all work, or by about 30 where it reaches 1.<sup>[estimated](../code/calc/variants/glaze_lasting_quantum_steps.py)</sup> On ML-DSA-87's verifier the level is kept by [wider constants and a tossed name](../proofs/glaze-lasting-quantum-keys.md#6-figures), which are not specified. Both figures presuppose static corruption, one description, one run of key generation and free databases.

| row | $`T`$ of $`N`$ | blocks, groups | plain proof | tossed proof |
|-|-|-|-|-|
| 142 | 17 of 25, groups of four | 5, 2 | 236; 685 (16.8) | 215; 501 (17.7) |
| 141 | 17 of 25, groups of three | 5, 2 | 262; 711 (17.3) | 229; 508 (17.3) |
| 147 | 13 of 19, groups of three | 6, 1 and 5, 2 | 166; 501 (17.1) | 149; 367 (17.4) |
| 211 | 7 of 10, ML-DSA-65 | 5, 2 | 171; 299 (16.5) | 157; 227 (17.6) |

**Table 6.** The first signature of a set: kB sent; received by the busiest party (rounds), in the mean of 100 signatures, each on a new pool, run on dealt signing keys that were checked on one or two listed sets, and on dealt stores but for the tossed cells of rows 142 and 147.<sup>[measured](../benchmarks/designs/glaze-lasting.md)</sup> With no dealer the plain proof took 234; 689 (16.6) on row 142 and 161; 496 (16.4) on row 147. A party works 0.5 to 1.1 core-seconds for it with AVX2, at 17 of 25 about half on leaves. A set-up took 24 rounds, 37.4; 24.3 MB and 32 core-seconds at 17 of 25, and 30.8; 21.2 MB and 24 core-seconds at 13 of 19.<sup>[measured](../benchmarks/designs/glaze-lasting.md)</sup> At 17 of 25 the figures are the mean of ten keys. At 13 of 19 they are those of a set-up that completes, as ten of eleven runs did. With [the run that ended early](../benchmarks/designs/glaze-lasting.md#runs-setup-t13-n19-f12-row147-format87-signers13-kind1-blocks6-groups1-tree1-more0-setup1-generated1), the five generated keys took 33.1 MB in the mean.

[The crate's vectors](../code/glaze/lasting/vectors) sit in separate files, one to a part: arithmetic, columns, transfers, set-up, session, coins, relation and signing. End-to-end runs use a form of small rank and short digits that only the tests have. The set-up runs on an insecure engine that belongs to the tests, so the lattice engine appears in no vector. The set-up reaches its end at 3 of 5, 4 of 4 and 13 of 19, and round 11 at 17 of 27, with two squared ciphertexts and two groups. At the full form, two lines fix the weights of step 10 for 17 of 25 and for 2 of 32, the second being the setting at which they read the most coefficients of $`\gamma`$ (step 9 of section 5). No run reads these weights at $`N - T \gt 6`$. In each kind, one run of [signing.txt](../code/glaze/lasting/vectors/signing.txt) continues into a second block, call and group and after that into a second pool, and one run uses a key on groups with a set whose numbers do not match its places. [A second program in Python](../code/glaze/lasting/reference), written from this text, regenerates every line except those marked given in session.txt and the slots in coins.txt, which it reads as inputs. In the order of a signer's secret draws, which Glaze leaves free, in the commitment and in the insecure engine, it follows the code. In keys, dealt stores, seeds, the meter and the order of steps it follows the tests.
