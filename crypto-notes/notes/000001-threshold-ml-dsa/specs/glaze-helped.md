# Pingo with helpers: specification

We specify key generation on seeded groups, that is, sets of parties whose members hold a shared seed ([section 4](#4-the-key)), along with the form of [Pingo](../ideas/test-hidden/pingo.md) for helpers and larger groups, in which helpers are online and masks are derived from seeds. Any $`T_0`$ of the $`N`$ key holders can approve a message. The protocol is run by a signer set of $`T = 2f + 1`$ holders, no more than $`f`$ of the $`N`$ holders are corrupt, and an unmodified ML-DSA-65 verifier accepts the signature. With $`T_0 = f + 1`$, every approver except one may be corrupt. A key that bars holders outside the signer set from approving can leave fewer sets able to approve (section 3). This file builds on the plain form of [Pingo's specification](pingo.md), called the base below, and cites by section each part it reuses without change. For the idea, see [the page](../ideas/test-hidden/pingo-wider-check.md). [One proof](../proofs/pingo-wider-check.md#21-helpers) covers the rules for helpers, [another](../proofs/glaze-helpers-whole.md) the keys, parameter sets and theorem, and [a third](../proofs/pingo-helpers-as-specified.md) the step to this form. The implementation is under [code/glaze/helped](../code/glaze/helped/README.md).

*Words.* The *host* is the machine or program, with its store and all processes on that store, that runs a party.

## 1. Overview

Here, as in the base, a signer set $`S`$ of $`T`$ holders prepares a *pool* before any message is known, and in each block $`T'`$ signers are *active* while the rest are *idle*. The *keepers* are the first $`f + 1`$ active signers. Relative to the base, this form changes two things. The first is that the request carrying the message also names a set $`V`$ of $`T_0`$ *approvers* drawn from all $`N`$ holders; signers not in $`V`$ are *helpers*, which participate in the checks but do not approve. The second is that the key's seeds are distributed to groups all of size $`g`$, separately from those holding its pieces, so that a piece can have few holders.

| Phase | Rounds | Who replies | What changes |
|-|-|-|-|
| Name, Coins, Roots, Toss | as in the base | all of $`S`$ | on some keys the request names the active signers of the pool |
| Commit, for each block | 1 | active | nothing |
| Reveal | 1 | all of $`S`$ | the content names $`V`$; helpers bind it with no approval; pads of keepers also wait for approvers outside $`S`$ |
| Approve from outside | beside Reveal, or before it | approvers outside $`S`$ | one key for each keeper, on the message alone |
| Score, Prove; Answer | 1 each | active; all of $`S`$ | nothing |

## 2. Conventions

[Section 2 of the base](pingo.md#2-conventions) holds, with one change: on some keys the places of a signer set follow another order (section 5). A *set* of parties takes 8 bytes, with bit $`i`$ set for party $`i`$. The functions H, Hk, Stream, fe, pack and Draw and all labels are the base's. Two labels of H are new: helped-content and helped-approval. Tests of the base keep their names there, (G), (K), (N) and (C). The new tests are (A1) to (A7).

## 3. Parameters

A *row* is one line of Table 1 with the line of Table 2 for its key. All rows have $`T = 2f + 1`$ and cells of 10 bits. The derived numbers, the window, $`V_1`$, $`V_2`$, the shells and the entries are those of [section 3 of the base](pingo.md#3-parameters). Beside its row a key fixes $`T_0`$, with $`f + 1 \le T_0 \le N`$, and on two of its three kinds, teams and triangles, its lists. [Section 4](#4-the-key) says who holds the pieces on each kind; on teams, the parties are split into $`T'`$ teams, each of which holds one piece. A key is *open* if holders outside a signer set may approve, which needs $`N \gt T`$, and *closed* otherwise. On a closed key on teams the signer set holds $`V`$ and a member of each team, so a set $`V`$ can approve only if $`T_0`$ plus the count of teams that it misses is at most $`T`$.

**Table 1.** The rows, from [Table 3 of the proof](../proofs/glaze-helpers-whole.md#3-the-rows), and numbers derived from them.

| Key | $`N`$ | $`f`$ | $`T'`$ | dev1 | dev2 | $`B`$ | $`\Lambda`$ | $`n_E`$ | Bt | $`v_0`$ | $`v_1`$ | far | extra |
|-|-|-|-|-|-|-|-|-|-|-|-|-|-|
| ramp | 5 | 2 | 3 | 115,000 | 20,250 | 0.0658 | 1.07 | 12 | 398,162 | 396 | 2,612 | 5,376 | 50 |
| triangle | 5 | 2 | 3 | 115,000 | 20,000 | 0.0597 | 0.97 | 12 | 361,250 | 359 | 2,575 | 5,376 | 50 |
| stock triangle | 5 | 2 | 3 | 100,000 | 21,250 | 0.0822 | 1.34 | 13 | 497,400 | 495 | 2,711 | 5,632 | 50 |
| ramp | 7 | 3 | 4 | 117,500 | 20,500 | 0.0803 | 1.52 | 13 | 485,903 | 562 | 2,778 | 5,632 | 51 |
| triangle | 7 | 3 | 4 | 115,000 | 20,500 | 0.0682 | 1.29 | 13 | 412,685 | 477 | 2,693 | 5,632 | 51 |
| stock triangle | 7 | 3 | 4 | 105,000 | 21,750 | 0.0935 | 1.77 | 14 | 565,777 | 654 | 2,870 | 5,632 | 51 |
| ramp | 9 | 4 | 5 | 120,000 | 21,500 | 0.0908 | 1.92 | 15 | 549,440 | 710 | 2,926 | 5,888 | 52 |
| ramp | 9 | 4 | 7 | 115,000 | 20,500 | 0.0564 | 1.41 | 13 | 341,282 | 521 | 2,737 | 5,632 | 52 |
| ramp | 9 | 4 | 9 | 115,000 | 20,500 | 0.0425 | 1.20 | 13 | 257,171 | 444 | 2,660 | 5,632 | 52 |
| triangle | 9 | 4 | 5 | 117,500 | 20,750 | 0.0756 | 1.60 | 14 | 457,463 | 591 | 2,807 | 5,632 | 52 |
| stock triangle | 9 | 4 | 5 | 107,500 | 22,250 | 0.1027 | 2.17 | 15 | 621,448 | 802 | 3,018 | 5,888 | 52 |
| ramp | 11 | 5 | 9 | 115,000 | 20,750 | 0.0546 | 1.55 | 14 | 330,390 | 573 | 2,789 | 5,632 | 53 |
| triangle | 11 | 5 | 6 | 117,500 | 21,000 | 0.0826 | 1.92 | 15 | 499,820 | 710 | 2,926 | 5,888 | 53 |
| ramp | 13 | 6 | 13 | 115,000 | 20,750 | 0.0441 | 1.51 | 13 | 266,853 | 558 | 2,774 | 5,632 | 54 |
| triangle | 13 | 6 | 7 | 120,000 | 21,750 | 0.0868 | 2.18 | 15 | 525,235 | 806 | 3,022 | 5,888 | 54 |
| stock triangle | 13 | 6 | 7 | 112,500 | 23,250 | 0.1177 | 2.95 | 17 | 712,214 | 1,090 | 3,306 | 6,144 | 54 |
| ramp | 17 | 8 | 17 | 114,000 | 21,250 | 0.0451 | 1.77 | 14 | 272,904 | 654 | 2,870 | 5,632 | 56 |
| teams | 25 | 4 | 6 | 115,000 | 20,350 | 0.0539 | 1.25 | 13 | 326,154 | 462 | 2,678 | 5,632 | 52 |
| teams | 19 | 6 | 9 | 115,000 | 20,750 | 0.0543 | 1.55 | 14 | 328,574 | 573 | 2,789 | 5,632 | 54 |
| teams | 25 | 8 | 12 | 117,500 | 21,000 | 0.0547 | 1.80 | 14 | 330,995 | 665 | 2,881 | 5,632 | 56 |

**Table 2.** The keys. $`g'`$ is the largest number of holders of a piece, and $`L`$ the scale of shares. Variances are in squared steps of $`2^{-10}`$, for the two parts of a vector, and the weights $`\beta_{s,a}`$ are in units of $`2^{-20}`$. A ramp with $`T' = N`$ has one piece for each holder.

| Key | $`N`$; $`T'`$ | $`g'`$ | $`L`$ | piece | size $`s`$: noise; $`\beta_{s,0}, \dots, \beta_{s,s-1}`$ |
|-|-|-|-|-|-|
| ramp | 5; 3 | 3 | 6 | 198,298,641; 8,322,213 | 2: 224,716,716; 9,430,928; weights 356,553; 133,444 |
| ramp | 7; 4 | 4 | 12 | 182,480,410; 7,658,352 | 2: 464,599,364; 19,498,341; weights 217,641; 64,269 |
| ramp | 9; 5 | 5 | 60 | 251,569,657; 10,557,895 | 2: 1,484,521,892; 62,302,526; weights 77,583; 28,739. 3: 1,301,878,408; 54,637,331; weights 72,595; 11,905; 16,898 |
| ramp | 9; 7 | 3 | 6 | 20,906,156; 877,392 | 2: 66,153,905; 2,776,353; weights 297,691; 145,132 |
| ramp | 9; 9 | 1 | 1 | 10,871,636; 456,262 | none |
| ramp | 11; 9 | 3 | 6 | 11,746,803; 492,991 | 2: 42,437,432; 1,781,018; weights 298,289; 147,796 |
| ramp | 13; 13 | 1 | 1 | 7,765,455; 325,902 | none |
| ramp | 17; 17 | 1 | 1 | 6,039,798; 253,479 | none |
| teams | 25; 6 | the largest team | 1 | 27,179,090; 1,140,655 | none |
| teams | 19; 9 | the same | 1 | 18,119,394; 760,437 | none |
| teams | 25; 12 | the same | 1 | 13,589,545; 570,328 | none |
| triangle | $`2f + 1`$; $`f + 1`$ | 2 | 2 | 54,358,180; 2,281,309 | none |
| stock triangle | $`2f + 1`$; $`f + 1`$ | 2 | 2 | a stock vector | none |

*Triangle* is short for pairs and a triangle. The core of a stock triangle, that is the distribution of the signature itself, stands on [rung](../security/ladder.md) 2, the lattice problems of ML-DSA-65. The core of every other key stands on rung 3, MLWE at other distributions or sizes.

## 4. The key

The key is that of [section 1 of the proof](../proofs/glaze-helpers-whole.md#1-the-keys). Hk and Sample are those of [section 4 of the base](pingo.md#4-the-key).

**The description** is the string below. It reaches parties and verifiers over a channel that they trust, and did = Hk(description; description). Lasting seeds, identity keys and encapsulation keys are the base's. Lengths alone tell the keys apart, so whoever forms a description refuses a key of another length. A party's number is the place of its keys in the description, and in no other list.

| Field | Bytes | Value |
|-|-|-|
| version; form | 1; 1 | 4, for helpers online; 1, for masks from seeds, or 129 for a closed key with $`N \gt T`$ |
| kind; pieces | 1; 1 | 0 ramp, 1 teams, 2 triangle; 0 Gaussian, 1 stock |
| $`T_0`$; $`a`$; bits of a cell | 2 each | $`T_0`$; 0; 10 |
| the row | 72 | $`T`$, $`N`$, $`f`$, $`T'`$, dev1, dev2, $`10^4B`$, $`100\Lambda`$, $`n_E`$, in 8 bytes each |
| the key | 272 | 34 numbers in 8 bytes each: two variances of a piece (0 on stock pieces), two zeros, and three slots of ten numbers, which hold $`s`$, two variances of a noise and seven weights, by rising $`s`$; absent numbers are 0 |
| lists | 8 for each set | on teams the $`T'`$ teams; on a triangle the $`f - 1`$ pairs and then the triangle; none on a ramp |
| keys | 4,160 for each party | identity key, then encapsulation key |

The first byte differs from every first byte of the base, so neither implementation reads a description meant for the other. The first byte also fixes the rules on turns and places of section 5, and the rule of section 6 that idle helpers bind at Reveal; no request picks these.

**Seeds and pieces.** The *level* is $`g = \max(g', T - f)`$. List all sets of exactly $`g`$ parties in the lexicographic order of their members. Each such *listed group* has a seed of 32 bytes, which its members hold, and for the group at index $`m`$ the member of rank $`m \bmod g`$ *deals* it, with index and rank from 0. A *group* is a set of 1 to $`g`$ parties, and a party forms no root for a larger set. It refuses a run or a Load if a step would name one, or if $`g \gt N - f`$, which only a faulty build can meet. Each piece has a set of *holders*, one of which *carries* it into the key.

| Kind | Holders of the pieces, in order | Carrier | Sets that *can be active* |
|-|-|-|-|
| ramp | all sets of $`g' = N - T' + 1`$ parties, in lexicographic order | at index $`m`$, the holder of rank $`m \bmod g'`$ | all sets of $`T'`$ parties |
| teams | each team | the least number | one member of each team |
| triangle | each pair, then the three sides of the triangle | the least number | one member of each pair and two of the triangle |

```text
Root(G)     = Hk(root; sid, G, the seeds of all listed groups that contain G, in order)
Piece of G  = a draw on Hk(piece; salt, the parties outside G, Root(G)),   for the holders G of a piece
              Gaussian: Sample(piece variances), in steps of 2^-10
              stock: 2,816 values 4 - h, for each half-byte h < 9 in turn, the low half of a byte first
Noise of G  = Sample(noise variances of size s) on Hk(noise; salt, G, Root(G)),   for each group G of a listed size s
Estimate of G = the sum of the pieces that all members of G hold, plus the noise of G
sigma_G     = Hk(sigma; kid, G, Root(G); 32)
```

A stock piece reads its stream as far as it needs, so this draw never fails.

**Shares and rests.** Put $`D = 2^{10}L`$ on Gaussian pieces and $`D = L`$ on stock pieces. In an active set $`A`$, party $`i`$ forms $`D`$ times its share and $`D`$ times its rest, coefficient by coefficient:

```text
share = the sum over the pieces that i holds of (L / the count of their holders in A) times the piece
known = the sum over the listed sizes s and the groups G of s parties that hold i of beta_(s, |G and A| - 1) times the estimate of G
rest  = share - ((L known + 2^19) >> 20)
```

Each such group meets $`A`$, since both hold $`i`$. With no estimates the rest is the share. The shares of $`A`$ sum to the key plus its fraction, which is zero on stock pieces. [Shape](pingo.md#4-the-key) and its key check, (K1) to (K3), run on the rest at the scale $`D`$. The check must pass in each set that can be active and holds the party. Equal rests need one check, so a member of a team or of a pair runs one check, and a corner of the triangle runs two.<sup>[proof](../proofs/pingo-helpers-as-specified.md#3-keys)</sup>

**Key generation** takes the five rounds and Load of the base, lines 1 to 13, on the lists above. All that the base says on runs, fresh values and lengths holds, except that the index of a seed among the held seeds can reach 2,704,155. These lines change:

```text
Round 1   (G0) (a) version, form, a and the bits of a cell are as printed above; kind, pieces, the nine numbers and the 34 numbers are one row
               (b) f + 1 <= T_0 <= N, and under the form 129 also T_0 <= T < N
               (c) teams: T' sets of parties below N, none empty, no two meet, and each party lies in one
               (d) triangle: f - 1 sets of two parties and one of three, below N, no two meet
               (e) N distinct identity keys and N distinct encapsulation keys, each of the latter passing FIPS 203, section 7.2, and not blank, and no further byte
          seeds, boxes and dealers are those of the listed groups
Round 3   (G5) no draw of a held piece or an own noise fails, and the key check passes in each set that can be active and holds i
 7  p = the sum of the pieces that i carries.   Gaussian: as in the base.   Stock: img = A p_1 + p_2 mod q, and there is no frac
 8  stock: the masks under the label mask only
 9  stock: op_i = pack(23) of img, and pad_i has 4,416 bytes in place of 7,936, here and in (G7)
11  stock: t = the sum over l of img_l
12  stock: the record has no fr
```

A record has 8,224 bytes on Gaussian pieces and 4,704 on stock pieces. A party may carry no piece, and then contributes its masks. A party or a verifier reads a record only if the description passes (G0) and the record has its length, names did, has $`\mathbf{t}`$ below $`q`$, hashes to the kid that the caller gives, and has a certificate that passes (G8) on this kid. A verifier gives the kid that the group names. (G8) fails under a [blank](definitions.md#blank-keys) identity key, which (G0) does not test, so whoever forms a description refuses such a key. In round 1 a party sends $`64 + (N - 1) \cdot 1{,}600`$ bytes, and $`32(g - 1)`$ more for each seed that it deals. It keeps $`\binom{N-1}{g-1}`$ seeds.

## 5. A signer set

A signer set lists $`T`$ parties below $`N`$ in rising order. On a ramp, places, turns and slots are [the base's](pingo.md#3-parameters): $`T`$ turns in cyclic order if $`T' \lt T`$, and one turn otherwise. On teams and on a triangle a pool has one *named set* $`A \subset S`$ that can be active, which serves all its blocks as their one turn, number 0. There the places list the members of $`A`$ first and then the other signers, each part in rising order, so that the active signers have the places 0 to $`T' - 1`$ and a slot is a place. All points, weights, lists and signs of pads read these places. Groups, shares, rests and approval keys name parties, never places.

For $`S`$, and for $`A`$ where the kind names one, a party derives the values below. It refuses unless $`S`$ lists $`T`$ parties below $`N`$ in rising order and holds it, and (A1) holds, and it refuses if a draw or the key check fails.

```text
(A1) on a ramp no set is named;   on teams and on a triangle A lists T' members of S in rising order, and A can be active
```

The *set seeds* are the seeds $`\sigma_{S \setminus U}`$ of the groups that hold the party, for the sets $`U`$ of $`f`$ places. Such a group has $`T - f \le g`$ members. The *pair key* $`k_{ij}`$ is the seed of $`\lbrace i, j\rbrace`$, for each other holder $`j`$, inside $`S`$ or outside it, and the *own seed* is that of $`\lbrace i\rbrace`$. For each turn in which it is active, the party keeps the first part of its share modulo $`q`$, with $`D^{-1}`$ read modulo $`q`$, its scaled rest and the Shape of this rest.

Sections [5](pingo.md#5-values-from-seeds) to [8](pingo.md#8-the-relation-and-its-folding) of the base (values from seeds, the coins, an attempt at one signer, the relation) hold as printed, on these places and turns. A gate is read by its idle signer and by its keeper, in both roles.

## 6. The session

The steps, states, names and tests are those of [section 9 of the base](pingo.md#9-the-session), with the changes below. A signer reads its *role* in a block from $`V`$: it is an approver if $`V`$ holds it, and a helper otherwise. In both roles a block passes through the base's states, and all signers bind it at Reveal.

**Table 3.** Messages that change, with lengths in bytes.

| Step | Coordinator to party | Party to coordinator |
|-|-|-|
| Name | $`S`$, count of blocks, $`K`$ ($`2T + 4`$), then on teams and on a triangle $`A`$ ($`2T'`$) | as in the base |
| Reveal | $`b`$, $`V`$, all cm ($`10 + 64T'`$), then the padded sum ($`1{,}920K`$) to an active signer or its digest (64) to an idle one, then $`\mu`$ (64) to a helper | as in the base |
| Approve, to an approver outside $`S`$ | a set $`R`$ of receivers (8) | an approval key for each member of $`R`$, by rising number ($`32\lvert R\rvert`$) |

```text
pid      = H(pool; kid, request of Name, list), where the request holds A and the list follows places
ct       = H(helped-content; tr, b, mu, V, all cm, sum)
ap(j, i) = 32 bytes of H(helped-approval; k_ij, kid, mu, j, i)                the approval key of j for i
cover    = 48 bytes of H(cover; ct, j, i, x), for x = the gate of j for i if S holds j, and else x = ap(j, i)

Name      (C1) also asks that A is the named set for which the signer has loaded its key
Reveal    (A2) V has exactly T_0 members, where T_0 > f as Load has tested, all below N, and on a closed key all in S
  at an approver, on an approval: did, kid, signer set, party, context string and message
          (C14) as in the base, before the block is taken;   (A3) V holds the party;   (C6);   line 9
  at a helper, with no approval
          (A4) V lacks the party, and at an active signer the own cm stands at the own slot
 9' mu = the last 64 bytes of the request;   an active signer hashes the padded sum itself;   form ct
10' in both roles, idle j: send the gate for each keeper.   Active i: send sd, and as a keeper
    xor one cover for each idle signer j and one for each member j of V outside S
Approve, on an approval from outside: did, kid, party, context string and message
          (A5) the key is open;   (A6) the approval names the did at the head of the key's record, the kid and the party of this store, and is one from outside
          (A7) the context string has at most 255 bytes;   R has members, all below N, and lacks the party
11' mu = that of pure ML-DSA, from tr_pk, context string and message;   send ap(j, i) for each i in R, as party j
```

Approve reads a store and no pool. It keeps no state and may come again, and then repeats its bytes; a refusal changes nothing. An approval for a signer set and an approval from outside are two kinds of word, and no call takes one for the other.

**The coordinator** picks $`V`$, forms $`\mu`$, and sends Reveal to all signers. It asks each approver outside $`S`$ for its keys toward the keepers of the block, or takes those that it kept for this kid, $`\mu`$ and these keepers. It removes the covers and tests (C7) itself. If an sd does not open, it holds Score back and drops the keys that it kept. Otherwise it goes on as in the base. Combine subtracts $`c`$ times the fraction on Gaussian pieces only.

A signature needs $`T_0 - f`$ honest approvals of its context and message under this kid.<sup>[proof](../proofs/pingo-helpers-as-specified.md#1-the-theorem)</sup> A closed key has [level 2](definitions.md#forgery) for the threshold $`T_0`$, read at approval (level 4 at $`T_0 = T`$), and an open key has level 1 and not 2.<sup>[proof](../proofs/pingo-helpers-notions.md#4-levels)</sup> A request here is did, kid, $`S`$, context and message, and names neither $`V`$ nor $`A`$, so at $`N = T`$ levels 1 and 2 differ only by commands under which no step runs.

## 7. Tables of inputs

A party reads each input by [the rule on tables of inputs](definitions.md#descriptions-inputs-and-parameter-sets). Table 4 follows Table A of [the file on keys and rows](../proofs/glaze-helpers-whole.md#1-the-keys). Table 5 follows Table B of [the file on helpers](../proofs/pingo-wider-check.md#1-setting-and-set-up), [its Tables C and D](../proofs/pingo-wider-check.md#34-the-relation-the-rows-and-the-folding) with [gates from all idle signers](../proofs/glaze-helpers-whole.md#4-the-theorems), and Table A of [Pingo's proof](../proofs/pingo.md#3-the-protocol). A round of key generation takes its run at once, so a refusal ends the run. A refusal ends the pool or uses the block up, except at (C14), a request of Name, a request for no block of a ready pool, Load, Approve and the work ahead.

**Table 4.** The description, key generation and the store.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| describe | row, form, $`T_0`$, lists; keys of each party | trusted; tested | the caller, with $`T_0`$ and the lists by duty 3; the keys from their owner, on the trusted channel; 4,160 bytes each; the place is the number |
| take a description | description | trusted | the caller, on the trusted channel; at most $`f`$ places are corrupt, and a place under whose keys others can read or sign counts among them; the tests on [blank keys](definitions.md#blank-keys) catch slips only |
| | version, form, numbers | tested | (G0) (a) |
| | $`T_0`$; teams; pairs and triangle; keys | tested | (G0) (b); (c); (d); (e), and (G1) in a run |
| | the did that a lasting seed serves | trusted; tested | the host, from the description that it trusts at the first run and then from its own disk, where it stands before the first run sends; (G1) refuses a description with another did |
| | level, listed groups, dealers, pieces, carriers, groups of estimates, sets that can be active, $`L`$, $`D`$, lengths | formed | the row and the lists; a run and a Load test the level (section 4) |
| each run | lasting seed, 64 fresh bytes | trusted | the caller; each call of round 1 starts a new run |
| | the run that a reply is for | picked | one in memory, which takes its next round only |
| round 2 | $`N`$ digests cm | tested; free | (G2) at the own place; the others are free |
| | a parcel from each other party | tested | (G2); one seed for each listed group that the sender deals and both hold; an empty box travels with its ciphertext and tag |
| round 3 | $`N`$ coins; a value same from each other party | tested | (G3), at the own place too; (G4) |
| | $`\rho`$, salt, pieces, noises, rests, masks, contribution | formed | after (G3) and (G4); (G5) |
| round 4 | $`N`$ pairs of com and cov | tested; free | (G6) at the own place; the others are free; cov has 7,936 bytes, or 4,416 on stock pieces |
| round 5 | $`N`$ strings sd | tested | (G7), at the own place too |
| | fractions, images | free | under the pads of these strings; images below $`q`$ by (G7) |
| | $`\mathbf{t}`$, record, kid | formed | the string is on disk before the signature leaves |
| any time | a timeout | trusted | the host's clock; it wipes a run and drops no string |
| Load, also at each start | the string | trusted; tested | the party's own disk, which only its own steps write; (G0), the tests on a record and (G9); runs, pools and approvals are gone |
| | the build | trusted | the host, by the duty on builds in section 10 of the base, which no step tests |
| | the name of the string: kid and number | picked; tested | the caller, as it filed the string; the number at the head and the kid formed from the record equal them, and the caller compares this kid with the one in use, or with the one that the party's word will name, and this number with its own |
| | $`N`$ signatures | tested | (G8); from anyone |
| hand out | a request | free | record and certificate go to anyone |
| drop, erase | the kid in use | trusted | the group, through the caller; by the duties of section 8, and never on a word of the coordinator |
| a verifier, or the coordinator, takes a key | description; the kid in use | trusted | as a party takes them |
| | record, certificate | tested | from anyone; (G0), length, did, $`\mathbf{t}`$ below $`q`$, (G8); kid and the public key are formed, and kid equals the kid in use |
| derive | $`S`$, $`A`$ | trusted; tested | the caller; a store under version 4, form 1 or 129, where no other file names its own; section 5 and (A1) |
| | roots, seeds of groups, shares, rests | formed | the store, for groups of 1 to $`g`$ parties that hold the party |
| the relay | all messages | free | it holds no secret |

**Table 5.** Signing.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| each step | fresh bytes | trusted | the caller; 64 at Name, 16 of them the number of duty 8, and 32 at Roots, Commit and Score |
| | the pool that a message is for | picked | one in memory; each Name starts a new one |
| Name | key, bounds on blocks and $`K`$ | trusted | the caller; a store under version 4, form 1 or 129, that Load passed, with its row, $`T_0`$ and lists |
| | $`S`$, $`A`$ | formed | (C1): equal to those of the loaded key |
| | count of blocks, $`K`$ | tested | (C1) |
| | places, turns, keepers, lengths | formed | row, $`S`$ and $`A`$ |
| Coins | list of $`T`$ strings | tested; free | (C2) at the own place; pid is formed |
| | replies of the engine but the last | as the base | (N1), (N2) |
| Roots | the reply to Verdict | as the base | (N1), (N3); its message is formed after its pass; (C3) |
| Toss; Ready | masked $`\kappa`$ and roots; coefficients | as the base | (C4), with its own copy at its place; (C5) |
| Commit to Answer | $`b`$ | picked | a block of the ready pool, in the state that the step needs |
| Reveal | $`V`$ | picked | (A2); ct hashes it |
| | role, covers | formed | $`V`$ and the turn; (A3), (A4); gates and approval keys from its pair keys |
| | all cm; padded sum or its digest | as the base; free | the own cm by (C6), or by (A4) at a helper; the others are free |
| at an approver | approval, context, message | trusted; tested | its host; (C14), (C6); $`\mu`$ is formed |
| at a helper | $`\mu`$ | free | 64 bytes |
| Approve | the store | picked | one under version 4, form 1 or 129, that Load passed; (A5); the step keeps no state, may come again and repeats its bytes |
| | approval, context, message | trusted; tested | its host; (A6), (A7); $`\mu`$ is formed |
| | $`R`$ | picked | (A7) |
| Score; Prove | all sd; $`k`$, scores | as the base | (C7), with its own sd from the request; (C8) to (C10) |
| Answer | $`k`$, scores, proofs | as the base | (C11) to (C13), with its own copy of its proof |
| | $`\tilde{c}`$ | formed; free | (C12) at an active signer, and free at an idle one |
| ahead | $`b`$ | picked | the caller; a block of the ready pool that is not used up, once; points of leaf masks are formed, nothing is sent, and a refusal changes nothing |
| close | a pool or block | trusted | the caller, on public values; what closes is wiped |
| the coordinator | record, replies, approval keys | free | it holds no secret; for progress it takes $`S`$, $`A`$, sizes, context and message from its caller and the record as Table 4 says; a false value ends a block or pool and identifies nobody |

## 8. What opens, and what the caller must ensure

[Section 10 of the base](pingo.md#10-what-opens-and-what-the-caller-must-ensure) holds here whole, as it stands for the base's plain form: the values that open, and the duties on fresh bytes, pools, memory, stores, builds, runs of key generation, lasting seeds and the naming of a kid. Two more values open, in round 3 and at each derivation for a signer set: the places of the refused half-bytes of a stock piece, and the verdict on the half-byte after its last value. The kept values depend on neither. The theorem holds with [all these values in view](../proofs/pingo-helpers-as-specified.md#1-the-theorem).<sup>proof</sup> Sets, roles, $`\mu`$, the tests (A1) to (A7) and the test of the level are public. The following duties are new here, or read differently.

1. *One protocol for a key.* No step of the base, or of another form, runs on a store, a seed or a share of this key. The base's steps would sign on $`T`$ approvals where $`T_0 \gt T`$, and these steps on a key of the base would sign with signers that approved nothing. The calls of both crates test version and form, but the code turns on the base's feature for other crates, which leaves this duty to the caller. [The proof for several descriptions](../proofs/pingo-helpers-committees.md#1-the-game-and-the-theorems) counts such a step as a corruption of the party.
2. *One description for a lasting seed.* As in the base, which shares the labels of enrolment, the host writes did durably beside the seed before the first run sends, never writes another, and gives it from its disk to each later run, which refuses each other description. So the test also finds a seed that serves the base or another form. A restore to a state before this write voids it. Forgery does not need the test of (G1) on did if the seed serves descriptions with the first bytes 1 to 5 only, a process loads whole strings, approvals name did, the host binds each description to one group, and all bytes that a caller draws are fresh also after the restore, but for 16 of the 64 of a run and of Name.<sup>[proof](../proofs/pingo-helpers-committees.md#1-the-game-and-the-theorems)</sup> A seed that serves again cannot be erased, and it counts as corrupt in each description once it is so in one. With the record and a recording of round 1, any $`N - g + 2`$ long-term seeds give the key,<sup>[proof](../proofs/pingo-helpers-committees.md#7-rules-and-limits)</sup> and on the 17 parameter sets of this file with $`N = T`$ so do 20 to 40% of the sets of $`f + 1`$.<sup>[computed](../code/calc/variants/helped_committees.py)</sup>
3. *Lists.* Whoever forms a description picks $`T_0`$ and the lists. The bound $`f`$ counts all $`N`$ holders, also those outside each signer set, and a host that runs $`k`$ parties counts $`k`$ times. A large team raises $`g`$, so that a party holds more seeds and fewer stores hold them all.
4. *Sets.* The caller picks $`S`$ and $`A`$ and loads the key for them. On teams and on a triangle the load moves between members only if later pools name other sets.
5. *Approvals for a signer set* come from the application, with did, kid, set and party from its own record, as in the base; did is that of the description for whose parties it approves, never a copy from the group, and is never read from the store or from the record of kid. The host enters a description for one group only, for life, on one lasting seed or on two, by [the rule on copies of a committee](definitions.md#reports-and-committees), and no step tests this. Otherwise a second group can hand over this description as its own, did and kid then match, and $`T_0 - f`$ approvals for that group sign under this key. If (C14) compared no did and callers took kid from a group alone, the group of another description could name this kid. At $`T_0 \le T`$ the adversary could then forge on $`T_0 - f`$ approvals for such groups, which is one at $`T_0 = f + 1`$.<sup>[proof](../proofs/pingo-helpers-committees.md#3-words)</sup> One approval serves any number of blocks, all sets $`V`$, and all sets $`A`$ for which the caller has loaded the key. The coordinator picks among these sets and among the signatures, so the bytes of a signature serve as no seed and no identifier. A host gives a call no approval on the word of a request, and keeps none over a restart. If applications approve $`V`$ too and hosts refuse a Reveal on another $`V`$ before the step, a closed key has level 4, with $`V`$ read as the signer set of the request.<sup>[proof](../proofs/pingo-helpers-notions.md#4-levels)</sup> If hosts pass each approval to one Reveal, at most one block completes on a message under a closed key for each $`T_0 - f`$ honest approvals, which caps its signatures.<sup>[proof](../proofs/pingo-helpers-notions.md#3-strong-unforgeability)</sup>
6. *Approvals from outside* are a second kind of word, which the application gives by name, with did, kid and party from its own record, where did is that of the description for whose parties it approves. It never copies this did from the group or reads it from the store or from the record of kid, and the host enters the description for one group only, for life, as in duty 5. If (A6) compared no did and callers took kid from a group alone, one such word for another description could forge at $`T_0 = f + 1`$, from a machine that needs no pool and names no signer set.<sup>[proof](../proofs/pingo-helpers-committees.md#3-words)</sup> The host never makes one from an approval for a signer set. The keys that it sends serve all later blocks on this message under this kid, in all signer sets that lack the party, and nothing takes them back. A group that wants level 2 at $`N \gt T`$, or the strong form above level 0, takes a closed key. On an open key with $`T_0 \le N - T + f`$ only hosts of signers can cap the signatures of a message, by counting the blocks that they bind on its $`\mu`$ in both roles, and requests to helpers spend this cap with no approval.<sup>[proof](../proofs/pingo-helpers-notions.md#5-the-specified-forms-and-limits)</sup>
7. *Helping needs no approval.* A helper serves each request that passes its tests, so whoever can send requests spends its blocks and drives it through Score, Prove and Answer. Approvals do not pace these steps on secrets, and only the duty to take a pool's messages from one authenticated coordinator does, which matters on a host with physical leaks or faults. A fault counts as a corruption of its party. Since a helper takes $`\mu`$ from the request, at $`T_0 = f + 1`$ one skipped test (A4) at the honest member of $`V`$ gives a signature with no honest approval, beside $`f`$ cheaters.<sup>[measured](../code/glaze/helped/tests/plays.rs) with the test dropped</sup> A host may refuse to help at any time, by a rule that reads no secret of a store or pool, and it closes each block that does not reach the end of Answer. A host that sends a message again repeats its bytes, as in the base, and it knows a repeated request by a number that the link gives each message, since two replies of the engine can be equal in a small pool.
8. *A number in the bytes of Name.* Each host writes the number of [limit 2 of the base](pingo.md#10-what-opens-and-what-the-caller-must-ensure) over 16 of the 64 bytes, whatever it believes of its source, and restores no process from a snapshot. It raises the number durably before use, and a number that it cannot read stops Name. If the number is a plain counter of the calls of Name, the bound for helpers online on seeds, and not those for helpers ahead or on dealt masks, also holds where the other 48 bytes are known and are stuck or a function of the counter, for static corruption, classical queries and one description, with $`NQ_n^22^{-257}`$ for $`Q_n^22^{-257}`$, times $`R_0`$ if the strings differ by store, and $`Q_h^22^{-512} + Q_h2^{-512}`$ more for each key. Bytes that an adversary steers cost up to $`Q_h^22^{-257}`$, the price of a collision on the 32 bytes that Name sends, which is a repeat at Name (limit 3).<sup>[proof](../proofs/pingo-helpers-as-specified.md#known-bytes-at-name)</sup>
9. *Counts.* The theorem holds for [any count](../proofs/hash-query-cap.md#4-pingo) of classical calls of the hashes, and up to $`2^{64}`$ runs of Name over all keys, and under one key $`2^{62}`$ pools, $`2^{72}`$ prepared attempts and $`2^{64}`$ blocks that are proved or answered, which nothing here counts.

The following limits, most severe first, apply in addition to those of [the proof](../proofs/glaze-helpers-whole.md#6-what-dropped-rules-give-away-and-limits) and limits 2 to 4 of the base.

1. *Leaked stores reveal the key.* Any $`N - g + 1`$ stores together hold all seeds, whenever they leak. At $`N = 2f + 1`$ these are $`f + 1`$ stores, also on a ramp with more active signers. On teams, one store from each team gives the key, and each store beyond $`f`$ can recover one hidden piece. The stores of any $`f + 1`$ signers of a recorded pool open its masks at any later time, and where rests are pieces the key then follows from the recorded releases of such pools. On six teams among 25, about 350 releases gave the key when five active signers lost their stores,<sup>[measured](../code/experiments/attacks-pingo/tests/helped_online.rs)</sup> and 6,000 or more when two active and three idle signers did.<sup>[measured](../code/experiments/attacks-pingo/outputs/helped_online.out), scaled from 700</sup> For stores of active signers the count is at most about 800, 2,200 and 3,900 on 6, 9 and 12 teams.<sup>[estimated](../code/calc/security/pingo-one-store-more.py)</sup> For $`T_0`$ up to $`N - T' + f + 1`$, the stores of the $`f + 1`$ keepers of a block can sign at once without any honest approval, also where they do not hold the key. Only keepers hold covers and locks, so after the pool only the other active signers must take part, and they do so as helpers if $`V`$ leaves them out. A closed key lowers this bound only to $`T - T' + f + 1`$.<sup>[measured](../code/experiments/attacks-pingo/tests/helped_online.rs) on six teams among 25 and on nine among 19, on stores that are read after the pool</sup> No step repairs or moves a store. On every row with $`N = T`$, the loss of one store ends signing; on teams the loss of a whole team does, and a team may consist of one party.
2. *One honest approval suffices to sign* at $`T_0 = f + 1`$, and helpers learn $`\mu`$.
3. *Copies and repeated bytes* are outside the model. Their consequences are those of the base's plain form, except that here they need no approval: two answers on one nonce reveal a share, and a copied pool scores and proves again. As in the base, a repeat at Name, or a pool restored before Commit, is stopped only by the gate of an honest idle signer, and only at a keeper. Helpers send gates for this reason. If only approvers sent gates, the coordinator could leave all honest idle signers out of $`V`$, at $`T_0 \le T'`$ by naming active signers only. Among five holders, 2,000 repeats at Name at one party revealed its $`\kappa`$ to about 2%, under all rules if both idle signers were corrupt, and no repeat gave a score beside an honest idle helper. With the gates of idle helpers dropped, such repeats and about 2,000 further releases, on one approval of this party and with two active cheaters, gave a hidden stock piece and a forgery.<sup>[measured](../code/experiments/attacks-pingo/tests/helped_online.rs)</sup> On teams and on a triangle this protection remains weak. A pool has one named set, so if its idle signers are the corrupt ones, no block has a gate, and a rest there holds a piece whole. On ramps with $`T' \gt f + 1`$ some active signers are not keepers, and at $`T' = T`$ there is no gate at all and a rest is a piece. The base's figure of $`2^{28}`$ signatures therefore applies to ramps with $`T' = f + 1`$ only, and on all other rows a repeat counts as a copy. The bound form of the base is not carried over.
4. *All $`T`$ signers must answer in each block,* and each team must have a member in $`S`$. A false message leads to an abort that identifies no one, and a false gate or approval key cannot be told apart from a false sd.
5. *Masked sums are not tested,* so a single corrupt holder can spoil a key during its generation, or keep a veto that test signatures do not reveal. Key generation requires all $`N`$ holders.
6. *Adaptive corruption* costs a guess of the corrupt set: 3.3 to 20.0 bits against a signature with too few approvals (4.0 to 20.8 for the win on contents), and the strong form costs what it costs in the base ([proof](../proofs/pingo-helpers-notions.md)). Against [quantum queries](../proofs/pingo-helpers-quantum.md), forgery, the guess and three readings of the strong form have bounds, for up to $`2^{104}`$ classical and honest calls and under the rule of section 10 on private draws. The core keeps its loss if the reduction holds a quantum database, and otherwise loses a factor of 2.3 to 37.7 bits, most at $`T' = f + 1`$. *Not covered:* several descriptions in the strong form. For forgery they may share a long-term seed, under the rules in duty 2 ([proof](../proofs/pingo-helpers-committees.md)). The terms for one key then grow by a bit for each doubling of the caps on runs of key generation on protected descriptions, which add up over parameter sets and levels. ML-DSA-87 counts for each seed that may serve these, and ML-KEM up to 24 times for each such seed and run. Descriptions of the adversary add calls, signatures and decapsulations, and no factor. Of what this file changes, Lean covers [the distribution of the hidden sum](../lean/Pingo/Sizes/Statement.lean) given the bare estimates, on Gaussian keys and for exact draws, and gives a [refinement proof from the code to a model of these steps](../lean/ties/Refine/PingoHelped/Main.lean "Refine.PingoHelped.session"), with no game and under premises that [a corollary on the code](../proofs/pingo-helpers-as-specified.md#5-the-code) proves on paper or names, among them a bound of $`2^{56}`$ turns on a [loop of the rounding](../lean/BOUNDS.md#s38). This loop rounds [the nonces](../lean/BOUNDS.md#s41). Model and code draw the challenge from [256 bytes](../lean/BOUNDS.md#s3) of its stream, and Answer goes on if they run out. Under these premises, over each sequence of calls on one pool, the code replies at most once to each step of a block, and to Score, Prove and Answer only after Reveal has replied on the block in the role that $`V`$ gives.<sup>[Lean](../lean/ties/Refine/PingoHelped/Traces.lean "Refine.PingoHelped.traces")</sup>
7. *The number of seeds grows* as $`\binom{N-1}{g-1}`$: 6 at $`N = 5`$, 12,870 at $`N = 17`$, and 735,471, or 24 MB, for 12 teams among 25 whose sizes are as even as possible. Less even teams among 25 can raise this to 2,704,156.
8. *Memory.* On the ramp with $`N = 11`$ and $`T' = 9`$ a pool keeps up to 0.41 MB for its points of $`\kappa`$, compared with 0.26 MB in the base.<sup>counted from the source, and [measured](../code/glaze/helped/tests/memory.rs) with the pool</sup>

## 9. Where this form departs from the proof

[Table 10 of the base](pingo.md#11-where-this-form-departs-from-the-proof) applies, except for its rows on the kinds of key, on the bound form, and on context string and message, since a helper takes $`\mu`$ from the request. For its row on the did, [a proof of its own](../proofs/pingo-helpers-committees.md) bounds forgery beside several descriptions for the keys of this file. For the parameter sets of Table 1, [section 3 of the proof](../proofs/glaze-helpers-whole.md#3-the-rows) stands for the paragraph on narrower words. [A further proof](../proofs/pingo-helpers-as-specified.md#4-signing) says what covers each row of both tables, but for keys and coins from a dealer, which no theorem covers, and its Theorem 1 gives the bound for this form.<sup>proof</sup>

**Table 6.** Further departures, and what covers each.

| In the proof | Here | What covers it |
|-|-|-|
| rows for helpers online, ahead and on dealt masks, and rows of the base on its own key | under version 4 the rows of Table 1, or in the form 2 those on [dealt masks](glaze-helped-dealt.md), and under version 5 those of [helpers ahead](glaze-helped-ahead.md); (G0) refuses all others, so no key has a centre | fewer rows |
| the version fixes the turns on a triangle, and the places on teams and on a triangle | turns go by pool, and the named set takes the first places | [section 4](../proofs/glaze-helpers-whole.md#4-the-theorems) allows both; its costs are for six turns in one pool |
| the version fixes whether idle helpers bind at Reveal or wait for Answer, and whether a description can bar approvals from outside | they bind and send gates; the form 129 | [the same section](../proofs/glaze-helpers-whole.md#4-the-theorems) allows both |
| the request picks kid, $`S`$ and $`A`$ | the caller loads a key for them, and (C1) compares | a narrower choice |
| a party forms no root for a set above the level | one test, at the start of a run and at Load, which refuse if a pair, the holders of a piece, a group of estimates or a group for signing has more members than a listed group that the party holds, or this group more than $`N - f`$ | beside single parties, these are all sets whose roots a step forms, and by [Lemma 2 (b)](../proofs/pingo-helpers-as-specified.md#3-keys) and [a claim on the level](../lean/ties/Refine/PingoHelped/Statement/Heads.lean) each has at most $`g \le N - f`$ members on masks from seeds ([dealt masks](glaze-helped-dealt.md#12-where-this-form-departs-from-the-proof) have a row of their own); with no test, a level that is formed too low makes the roots of all larger groups public, so that the coordinator alone reads their pieces and, under $`T - f`$, the set seeds, and so coins, masks, blinds and [κ](../proofs/glaze-helpers-whole.md#6-what-dropped-rules-give-away-and-limits); it forges at once where all pieces show (a ramp with $`T' = f + 1`$) or the pair keys do too, and a level above $`N - f`$ gives the cheaters all seeds, while honest runs still sign ([played](../code/experiments/attacks-pingo/tests/helped_level.rs) among five and nine holders) |
| a team, $`V`$ and the receivers are lists that are tested for repeats | sets of bits | one encoding, with no repeat |
| any holder may approve from outside | (A5) also refuses at $`N = T`$, where no keeper reads such a key | a further test |
| an approver gets context and message with the request | the caller passes them | it forms $`\mu`$ itself |
| 64 uniform bytes at Name, and no counter | a number over 16 of them (duty 8) | [Lemma 1 (c)](../proofs/pingo-helpers-as-specified.md#2-first-hops): the term $`Q_h2^{-448}`$ becomes $`Q_h2^{-320}`$ |

## 10. Test vectors

[runs.txt](../code/glaze/helped/vectors/runs.txt) pins seven whole runs: on three ramps, both triangles, teams with approvers outside, and a closed key. Each has a generated key, a pool on the engine and a signature, with kid, pid, lst, tr, ct, vw and digests of all messages. These runs also fix the order in which the code reads its private draws. This file leaves that order free, provided that each try and each value, salts, sd and seeds among them, reads bytes that no other reads, at a place that follows only from the inputs of its step and from its earlier reads, never from the bytes of a salt, sd, a seed or a string for Sample or the rounding, and in the streams of Roots from no input ([rule (L2)](../proofs/pingo-code-forms.md#1-layouts), which the code keeps). A draw of Sample counts as one value, and a second read of Draw(4) gives the same values again. [steps.txt](../code/glaze/helped/vectors/steps.txt) holds the description, level, store, places, shares, rests, seeds, pid, ct and approval keys of the same keys, and [a second program](reference/glaze_helped.py), written from this file, forms them again. [far.txt](../code/glaze/helped/vectors/far.txt) pins whole runs on the ramp among five holders, on a key from a dealer, that sign on blocks past 255 and call an attempt past 255; no run on teams or on a triangle does. No attempt in these runs has a void rotation. [tests/vectors.rs](../code/glaze/helped/tests/vectors.rs) replays all three files. [A further program](../code/glaze/helped/reference), written from the three files on helpers and those on which they build, replays runs.txt and far.txt whole, with the code's order of private draws.
