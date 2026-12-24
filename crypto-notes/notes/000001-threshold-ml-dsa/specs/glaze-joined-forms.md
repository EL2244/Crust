# Glaze in its joined form: hardened forms

This file specifies the forms of [the joined form](glaze-joined.md) of Glaze (the wide level 228 against quantum queries, the bound form against cloned processes, the late form, and version 4 of key generation, which makes keys for them). [The proof on the narrower key](../proofs/glaze-narrower-key.md), [on sized samples](../proofs/glaze-sized-samples.md), [on a small pool](../proofs/glaze-small-pool.md) and [on the tossed proof](../proofs/glaze-tossed-proof.md) cite it, as do the specifications of [the sized form](glaze-sized.md) and [the tossed form](glaze-tossed.md).

## 1. Forms

"Section J<i>n</i>" is section $`n`$ of [the joined form](glaze-joined.md), and "Table J<i>n</i>" its Table $`n`$. The letters G and C name sections as they do there. A *form* is a pair of a *kind* and a *level*. The kind is 1 (plain), 2 (bound, section 3) or 3 (late, section 4), and the level is 192 or 228 (section 2). [The tossed form](glaze-tossed.md) is the pair (4, 192), and has a file of its own. The pair (6, 192) names [the form on samples](glaze-sized-forms.md#2-the-form-on-samples), and nothing in this file serves it. The form (1, 192) is the joined form as its specification gives it, and no byte of it changes.

A list names one form beside its rows and sets, before the deal, and the form holds for the life of the key. A row keeps its number in each form. Off the form (1, 192), its *record* has 232 bytes: the 27 fields of section J2, then the kind and the level in 8 bytes each (248 bytes on the rows 140 to 149 [on groups](glaze-groups.md), where $`h`$ and v come before them). So the form enters the seed of a deal, the digest of an entry, the trials of Rate, the steering name sn, and through it the task and sid of each pool, and the binding of each proof. A party takes the form from its own list and never from a request.

- The test of a list admits the kinds 1 to 3 at both levels and the pair (4, 192), and refuses any other pair. The pair (6, 192) takes its tests and lengths from its own file. An entry names its form, and a load refuses another form than its list's, also where it reads no digest. The form of a dealt entry is stored with it, under the store's own test, and is never filled in from the list at a load. For a generated key did binds the form under kid. Off the form (1, 192) a kept pass of a file holds H_pass(the digest of the file, record), under the new label pass, in place of this digest (bd of section C6), so it serves one form.
- A group is built on a row in the form of the list under which its file was installed. A session starts, and a signer takes a pool, only if key and group have one form.
- The start of section J6 and the steps of section J7 serve keys of kind 1, and of kind 4 as its file says. For kinds 2 and 3 they run only inside the calls of the bound form (section 3), and for kind 3 with the changes of the late form (section 4).

Off the forms (1, 192) and (4, 192), three strings take 64 bytes in place of 32: the secret of the toss, the seed of a block's pads, and the bytes of a call, which are then all 64 bytes of the hedge. List reads the secret first from its stream, and Commit reads the seed first, as before. A call of kind 1 still takes 32 bytes from its caller. So the secret that Toss sends has 64 bytes and the request of Link lists $`64T'`$, the reply to Reveal has 64, and the seeds in the request for Prove take $`64T'`$. In all these forms the own key must stay secret.

## 2. The wide level

Level 228 changes the numbers in the argument of section J5 as given in Table 1, and leaves every label, constraint and order of draws unchanged. [The proof](../proofs/glaze-joined-quantum.md) is stated for these numbers and gives the error terms.

| | level 192 | level 228 |
|-|-|-|
| bytes of each digest that section J5 or List cuts to 48 | 48 | 64 |
| points; further values of a row; degree of a row and of the blind | 5; 5; 21 | 6; 6; 22 |
| combinations and masks; their degree | 5; 58 | 6; 60 |
| positions; polynomials of the degree test | 21; 17 | 26; 19 |
| columns of a block; in a layer; degree bound | 70; 35; 55 | 74; 37; 62 |
| the same for the key block | 97; 33; 53 | 101; 34; 59 |
| rows of G; $`M`$ | 70; 6.5 | 82; 7.5 |
| bound on the sum of the squares of z | 5,251,282,789,294,080 | 6,151,502,696,030,208 |
| $`\lfloor 2^{100}\log_2M\rfloor`$ | section J5 | 3,684,921,608,320,933,779,660,887,482,483 |
| places of y; of the bits | 533 to 602; 603 to 817 | 533 to 614; 615 to 829 |
| constraints of a block | 434 | 446 |
| most nodes of an opening | 200 | 240 |
| bytes of a proof before its nodes; at most | 16,628; 26,228 | 20,434; 35,794 |
| bytes of the proof on the key block | 26,453 | 36,684 |
| bytes of a kept cap | 24,576 | 32,768 |

**Table 1.** The two levels, with the bound on z, the layouts and the lengths of proofs at level 228 [computed](../code/calc/variants/glaze_wide_terms.py). Rows of 17 places, 49 and 76 rows, 2 and 3 layers, $`2^{14}`$ leaves, the work of 8 and 14 bits, $`\sigma`$, the 26 bits of an entry of z, salts and seeds of blocks stay.

- *Digests.* Leaves and nodes of a block's tree, its root, block digest, leaf digest, the tree of leaves, its filling with zero digests and the node of a block all take 64 bytes. An entry of List has $`64B + 128`$ bytes, and a path of a leaf $`64d`$.
- *Layout.* A layer has 23 rows. A mask takes four columns, and its last column lies 13 rows lower. A sent polynomial Q has 60 coefficients. At each point the first column of each of the six masks is not sent. So a proof for a block (for the key block) sends 1,197 (1,140) values of the degree test, 6 times 68 (95) values, 312 (468) masked values and 26 times 34 (51) entries of columns. A row of the degree test takes 46 (69) values, and the polynomial of sent differences in step 5 is zero at 18 to 23.
- *Places.* Places 135 and 830 to 832 are spare. A block's coins give 27 bytes for the bits, and then a value for each place from 132 on other than 615 to 829. The 82 constraints of the test come last, in the order of the rows of G.
- *Trials.* A trial draws 82 values of y, and keeps z by the rule of section J5 with the new bound and $`M`$.

## 3. The bound form

Keys of the kinds 2 and 3 run the steps of sections J6 and J7 only inside the calls of the bound form. Each request of a pool is taken in two halves. The party first sends gates on a node that binds the request to all before it, with each gate derived from the key that it shares with one other member. It makes the call of J6 only once the coordinator hands it the sum of the gates toward it. In a block the replies to Reveal, Score and Prove go out with the gates, under a seal that the gates toward the party open. No test of a sum of gates, in a pool or in a block, has an early exit. A seed, a score and each part of a reply to Prove stay secret until the next such test has passed, and only [the traces of the proof](../proofs/glaze-joined-bound.md#2-three-games) may show before. The first call, Open, derives the party's string for the pool from its own key and the inputs of its caller. Section 5 takes one input of Open as well, the digest bd of build and platform.

H is that of section J1, and the new labels are bound-link, bound-string, bound-part, bound-common, bound-node, bound-gate, bound-coins and bound-seal ([the crate](../code/glaze/joined/src/bound.rs) also keeps a digest of the party's own key, row, form, kappa, share and rest under bound-own, to test that a pool runs on one key, and never sends it). Plus on strings is exclusive or. A party takes 2 bytes, a set is its members in rising order, and j runs over the members other than i, in that order.

```text
lk_ij          = 32 bytes of H_bound-link(pair key, g, lower party, higher party)
Node(k, d, x, y, z) = H_bound-node(k in 1 byte, d, x, y, z);   a string that is not named is empty
gate(t, i, j)  = 32 bytes of H_bound-gate(lk_ij, t, i, j);   Gates(t) = gate(t, i, j) for each j;   K(t) = the sum over j of gate(t, j, i)
Cover(t, x)    = x plus the first bytes of H_bound-seal(g, the set, t, i, K(t))
Coins(t, x)    = H_bound-coins(v, t, x)
```

**The pool.** The two halves of a request are Take and then Start or Pass.

```text
Open     request: the task.   The caller gives bd (32 bytes, not all zero: a digest of build and platform), a count and 64 bytes, not all zero.
         the tests of J6 at a start, but for that of the reference string
         v || u = 64 + 64 bytes of H_bound-string(own key, g, i, bd, task, count (8), bytes);   keep v;   send u
Take 0   request: all u.   It has 64 T' bytes and the own u at the own place.   t_0 = Node(0, g, task, request);   send Gates(t_0)
Start    request: 32 bytes, equal to K(t_0).   The start of J6 on the task, the count 0 and the bytes Coins(t_0);   send its nonce
Take r   request: cut (4) || pd for each member (64) || C (cut bytes) || the own private part V,   for r = 1, 2, ...
         C || V is the reply of J6 to the round before, or the last delivery, and pd_l = H_bound-part(l, the private part of l)
         C and V have the lengths that the engine awaits;   pd_i = H_bound-part(i, V);   if C is the reply to List, the own entry stands at the own place
         t_r = Node(1, t_(r-1), r (4), H_bound-common(C), all pd);   send Gates(t_r)
Pass r   request: 32 bytes, equal to K(t_r).   The step of J6 on C || V;
           send its message in the clear, or keep the pool with v and trunk = t_r
```

A party takes one request in a round. A failed test of Take, a false sum of gates, a reference string that is missing, or at Start another key than at Open (other pair keys within the set, or another own key, set, row, form, kappa, share or rest) sends nothing and changes nothing. A signer takes a ready pool only under the same test. Each later failure ends the session, which then sends no gate.

**A block.** Below, "plain" names the request, call and reply of J7, with the lengths of section 1. The 32 bytes of gates follow the head, and they are no part of the plain request.

```text
Commit   plain request; the caller gives 32 bytes, not all zero.   Plain call on Coins(trunk, b (4) || bytes);   keep cm;   plain reply
Reveal   request: head || all cm || the root of the sums (64), or at level 228 with T' > T the K_b padded sums, from which the party forms the root
         the own cm stands at the own place;   e = the digest bound of J7, on all cm and this root;   plain call on head || e and the approval
         tR = Node(2, trunk, b (4) || mu || e);   send Gates(tR) || Cover(tR, plain reply)
Score    request: head || K(tR) || rest.   tS = Node(3, tR, plain request);   plain call on Coins(tS);   send Gates(tS) || Cover(tS, plain reply)
Prove    request: head || K(tS) || rest.   tP = Node(4, tS, plain request);   plain call on Coins(tP);   send Gates(tP) || Cover(tP, plain reply)
Answer   request: head || K(tP) || rest.   The block is spent.   Plain call;   plain reply
```

A request that fails a test before the gates have passed (of its head, of state, at Reveal of length, own place and approval, or of the gates) sends nothing and changes nothing. After these tests a refusal of the plain call sends nothing and leaves the block as J7 says. No reply is filled, so the length of a proof shows. The coordinator adds up the gates toward each member, forms the nodes, takes the seals off, and goes on as in J7. A false gate makes an honest reply open to other bytes, and it identifies no cheater.

**Duties.** Those of section J8 hold, but the form bears a copy, a restore and repeated bytes or counts at signers, and only there, under the rules below. Builds or platforms that can compute unequal values give unequal bd. Only Open reads bd, so a clone that resumes on another build or platform counts as corrupt. A process with a fault counts as corrupt too. The own key stays secret. The value v is as secret as a share, and it lives in memory with its pool. Each pool has a signer that is never corrupt or read, also later, and whose string only one process ever holds; a second Open on equal inputs counts as a second holder, in the same process too. A dealer takes fresh bytes and is never cloned or restored, since the seed of a deal names no committee and repeated bytes deal one key twice. With $`T`$ signers and $`T - 1`$ corrupt parties no copy is borne and no clone is tolerated. One flipped bit in the Commit of a clone keeps cm and passes all true gates, and the two answers then reveal the share of this signer. A retired block, a timeout or a lack of memory makes a process silent, by a rule on public values. A count that no restore rolls back gives a new string after a repeated draw. If no signer of a pool is good, the key is not covered: new bytes at Commit give new nonces, but two scores under one share of E and two proofs on one block still show. [Theorem 6 of the proof](../proofs/glaze-joined-bound.md#5-from-copies-to-joint-openings) takes these duties at level 192, and Corollary 8 there at level 228, for a dealt key. The caps of the proof also count what clones compute, and no code counts it.

| Step | more bytes in the request | more bytes in the reply |
|-|-|-|
| a pool of $`R = n + 10`$ rounds in J6, in all | $`96T' + 32 + R(64T' + 36)`$ | $`96 + 32(T' - 1)(R + 1)`$ |
| Reveal | $`64T'`$, and $`K_b\,\mathrm{cb} - 64`$ more where the sums are listed | $`32(T' - 1) + 32`$ |
| Score | 32 | $`32(T' - 1)`$ |
| Prove | $`32 + 32T'`$ | $`32(T' - 1)`$ |
| Answer | 32 | none |

**Table 2.** Bytes beside the form (1, 192), with the longer secrets of section 1 and at level 192. A pool takes $`2R + 2`$ rounds and a last delivery, and a block takes the rounds of J7.

[The vectors](../code/glaze/joined/vectors/glaze-joined-bound.txt) hold, at each level and on the key of row 207 in section J9, the first two rounds of a pool of one block (bd of value 5, the count 3, bytes of value $`16 + i`$), one block on dealt coins with the requests and replies of Reveal and Score in bytes, and a whole run on the insecure engine. The block goes around Open: v comes from zeros for bd, an empty task, the count 0 and the dealer's bytes, trunk is H_test-trunk of these bytes, and at level 228 the threshold is four, so that the sums are listed.

## 4. The late form

Kind 3 runs the calls of the bound form and changes the plain calls inside them. Each attempt's commitment carries a veil derived from the pair keys, and the veils of a set sum to zero. Each attempt also has a radius leaf, and these leaves lie under a root rt that every proof opens. The key is held on a grid. Rows, levels and rounds are unchanged. [The file on keys](../proofs/glaze-joined-keys.md) covers the grid. The theorems on the bound form take the plain calls, so no proof covers the changed calls of signing, under static or under adaptive corruption ([limit 8 on keys](../proofs/glaze-joined-keys.md#7-rules-and-limits)), and that signing in this form bears adaptive corruption with no guess of the corrupt set is [a conjecture](../ideas/test-hidden/glaze-joined-hardened.md#adaptive-corruption-without-a-guess). The new labels are veil and radius-leaf. Write dg for the length of a digest, 48 or 64 bytes by the level.

**Keys on a grid.** For $`N = T`$ the key is that of section J3. For $`N \gt T`$ pieces and noises are integers in steps of $`2^{-6}`$, drawn at $`4^6`$ times their variances. Shares and rests are the same sums of these integers, so their scale is $`D' = 64D`$. The sum $`\mathbf{S}`$ of all pieces comes with a public *centre* $`\mathbf{U}`$ in the same steps, such that 64 divides $`\mathbf{S} - \mathbf{U}`$, and the key is $`(\mathbf{S} - \mathbf{U})/64`$. On a recentred class $`\mathbf{U} = \mathbf{U}_0 + ((\mathbf{S} - \mathbf{U}_0) \bmod 64)`$, where $`\mathbf{U}_0`$ is $`\mathbf{S}`$ plus the dealer's noise, of variance $`4^6 \cdot 100\rho^2`$ in squared steps. On the other classes $`\mathbf{U} = \mathbf{S} \bmod 64`$. The centre takes the place of $`\mathbf{u}_0`$ in all that sections C3 and J3 say of it.

- An entry holds $`D'`$, and dealer and load refuse another scale. The dealer refuses unless the scaled shares of a set lie under $`2^{47}`$ and add up over the integers to $`D'\mathbf{s} + D\mathbf{U}`$, for a vector $`\mathbf{s}`$ as in section J3. Dealer and group refuse a missing centre, on a recentred class an entry of $`2^{36}`$ or more in size, and on the other classes an entry outside 0 to 63. They also refuse a centre unless at least a quarter of its values on each part are odd. This test finds faults only, such as an integer key times 64.
- *GridCheck* is the key check of section J3 with $`D'`$ for D, and with the bar $`2^{27}`$ for $`2^{21}`$. Under this bar the sums of step 1 stay under $`2^{65}`$ and its products under $`2^{138}`$, since they reach at most $`2^{12}`$ times [their bound of 2<sup>125.04</sup> under the bar of J3](../code/calc/variants/glaze_groups_rows.py), so these products take 256 bits, not the 128 of section C3. The test on the length of a rest reads $`D'`$ too.
- In steps 4 and 5 of section G6, $`\Gamma`$ and $`\mathbf{w}`$ divide by $`D'^2`$ and $`D'`$, while $`\kappa^{-1}`$ and $`\varphi`$ carry $`1/D`$. The product of the scaled rest and $`\kappa^{-1}\mathbf{g}_0 - \varphi\mathbf{w}`$ takes down(., 22) of section J2 in place of down(., 16). On 64 times an integer rest these steps give the values of section J3.
- A response divides the share by $`D'`$ modulo $`p'`$, and Combine takes off $`c\mathbf{U}/64`$ modulo $`p'`$ in place of $`c\mathbf{u}_0`$. It still adds the U of the pick, which is another vector.

**A block.** Attempt $`k`$ of block $`b`$ has the number $`a = bK_b + k`$ in its pool.

```text
rotation of (i, a), O~ of (i, a) = those of section J3, with a in the place of b
Veil(i, b, k)  = the sum over j of 256 k_A values below q from H_veil(pair key, sid, b (4), k (2), lower party, higher party),
                 with + if j > i and - otherwise;   3 bytes a try with the top bit cleared;   k_A is the count of rows of A
rl_k           = dg bytes of H_radius-leaf(ctx, k (2), salt_k, the residue of r_k - u in [0, P) in 8 bytes), for the radius r_k at 10 bits and the block's mask u at place 133
rt             = the root of the tree of section J6 over rl_0 .. rl_(K_b - 1), with ctx || 01 for ctx
Commit   D gives a seed of 64 bytes, and then for each k in turn the radius, the nonce and salt_k (64 bytes)
         the latent takes the rotation of (i, a);   the test for q - 1, the second draw and the cells read image + Veil(i, b, k) mod q
         op = seed || rt takes the place of the seed in cm, in the pads, in the reply to Reveal and in the request for Prove
Prove    the statement takes O~ of (i, a);   salt_k and the path of rl_k (dg d bytes) follow the path of the leaf in the reply
Answer   keeps the op of all members from the call;   for each proof, the entry that it sends for place 133, with this salt and path,
         must lead to the rt of its maker;   the statement takes O~ of (maker, a)
```

The veils of a set add up to zero, so the coordinator's sums, Steer and the tests of a call do not change. The places of refused tries of a veil may show. Veils, salts, leaves and rt are secret until they are sent and their seal has opened.

**Duties.** Those of section 3 hold. Each read of a store, a string or a snapshot counts as a corruption for the life of the key, and corruptions number at most $`T - 1`$ in all. The dealer erases all that section C3 lists. A dealer deals on the grid for lists of kind 3 alone, publishes one centre, and erases its noise. All processes run GridCheck as the one program.

| Step | more bytes in the request | more bytes in the reply |
|-|-|-|
| Reveal | none | dg |
| Prove | $`T'`$ dg | $`64 + d\,\mathrm{dg}`$ |
| Answer | $`(T - 1)(64 + d\,\mathrm{dg})`$ | none |

**Table 3.** Bytes beside the bound form at the same level. Commit expands one rotation and $`T' - 1`$ streams of about $`768k_A`$ bytes for each attempt.

## 5. Key generation, version 4

"Section K<i>n</i>" is section $`n`$ of [key generation](glaze-keygen.md), which specifies the versions 1 to 3 (the first byte of a description). Version 4 makes keys of all six forms for $`N \gt T`$, on the rows 201 to 205 and 211 to 214, and in kind 3 on the rows 221, 222, 223 and 225 too. All steps, tests and duties of version 2 stay but for the lines below, and [the file on keys](../proofs/glaze-joined-keys.md) has the proof, for classical queries. Its bounds reach signatures in the kinds 1 and 2 at level 192 only, and not for the late calls ([limit 8 there](../proofs/glaze-joined-keys.md#7-rules-and-limits)). Hk is that of section K2, and the new labels are build, parcel, veil, opener, seal, gate, hedge, fraction and wide. Plus on strings is exclusive or.

```text
description = 04 || level || kind || list || sets || cd || the keys of the parties
(G0)        also: the kind is 1, 2 or 3, at a level of section 1, kinds 1 and 2 refuse the rows 221 to 225, and cd is that of this form;   a process takes them from the description and never from a request
cd          as in version 2, on the records of the rows in their form;   on a list of kind 3, the number 6 follows in 8 bytes, for the bits of the grid
Round 1   the caller also gives bd, as in section 3, which is not zero;   (G1) reads the caller's bytes
 0  run reads Hk(build; lasting seed, bd, bytes) in place of the bytes
 3  pd_ij = Hk(parcel; did, i, j, ct_ij, box_ij, tag_ij);   send cm_i || pd_ij for each j to all, and the parcels as before
Round 2   (G2) all these values of i stand at index i;   each parcel that came has the digest pd_ji of the list;   each tag holds
 4  sid = Hk(view; did, the values of all parties in order)
 5  send coin + Hk(veil; 00, sid, i, the values same_ji that (G4) will test), and same_ij to j
Round 3   (G3), (G4), step 6 and (G5)
 9  op_i = the contribution, with no further bytes;   sd_i = Hk(opener; run, sid, op_i);   hk = Draw(4, 0; 64);   erase run
    com_i || pad_i = Hk(seal; sid, i, sd_i), 64 bytes and then the length of op_i;   send com_i || cov_i for cov_i = op_i + pad_i, and agree_ij to j
Round 4   (G6) the own com and cov stand at index i, and each agree_ji holds
10  lst = Hk(list; sid, com_0, cov_0, .., com_(N-1), cov_(N-1));   gate_ij = Hk(gate; lst, i, j, Root({i, j}); 32)
    send sd_i + Hk(veil; 01, lst, i, gate_ji for each j), and gate_ij to j
Round 5   reply: all sd, then 32 bytes.   (G12) these bytes are the sum over j of gate_ji;   this test comes first and has no early exit
          (G7) for each l, the own place too, sd_l gives com_l and then pad_l;   op_l = cov_l + pad_l;   the tests on the values follow
13  the hedge of the signature is Hk(hedge; hk, kid, i; 32)
```

The coordinator sees all values same and all gates. It takes the veils off before it lists coins and sd, and it hands a party the sum of the gates toward it and no single one. The calls of version 4 refuse a description of another version, and the reverse. Keys gives keys in the form of the list, and a group is built only on tables that were installed in this form.

In the kinds 1 and 2 the contribution is pack(v_i), if any, and pack(y_i) of steps 7 and 8, and the tests on the values in (G7) and step 11 are those of version 2. In all kinds step 12 takes lst from step 10.

**Kind 3.** Sample reads each variance num / 2^16 as num / 2^4, for pieces, noises and psi. ShareAndRest runs on these integers as it stands, the scale is $`D' = 64D`$, and GridCheck serves in (G5) and in step 14. Let P be the sum of the pieces that $`i`$ deals. A mask is added if $`j \gt i`$ and taken off otherwise, and each stream reads salt, {i, j} and Root({i, j}).

```text
 7  F_i = P +- the low 6 bits of one byte of Hk(fraction; ..) for each coefficient, modulo 2^6, packed in 6 bits
    on a recentred class:  V_i = P + psi +- 4 bytes of Hk(wide; ..) for each coefficient, modulo 2^32, in 4 bytes
 8  I_i = the image of P +- values below q from Hk(mask; ..), as in step 8 of version 2;   op_i = F_i || V_i, if any || pack(I_i)
(G7) the values of each I_l lie below q;   on a recentred class each value of U0 = the sum of all V_l, as a signed word, is under 2^24 in size
11  Phi = the sum of all F_l modulo 64;   U = U0 + ((Phi - U0) mod 64) on a recentred class, and U = Phi otherwise
    t = (the sum of all I_l, less the image of U) / 64 modulo q
12  the record holds pack(U >> 6), on a recentred class, and pack(Phi) in the place of pack(u_0)
    (G8) refuses a value of the first part, read centred, above 2^18 in size, and a value of Phi from 64 on
13  the entry of a listed set is pack(xhat) || pack(rhat >> 12) || pack(rhat mod 2^12)
```

For every value that Sample can return, a draw lies under $`2^{18}`$ in magnitude, the sum of all draws of one level under $`2^{35}`$, and $`Y`$ under $`2^{60}`$ ([Lemma 1 (a) on keys](../proofs/glaze-joined-keys.md#1-the-key-on-a-grid)). The first program of section K3 therefore empties its 32-bit sums after $`2^{12}`$ draws, and the second keeps draws in 32 bits on ML-DSA-65 from 13 of 19 on. No test reads a degree, so in this kind one party can spoil a key undetected or retain a veto over it. The trial of section K5 serves on each class, but a veto shared by several cheaters fails only on sets that contain none of them. It is therefore found only by a signature from each set of $`T`$, of which there are 120, 27,132 and 1,081,575 on the three classes. It is not found if more than $`N - T`$ parties share it, or if the coordinator of the trial, or anyone able to alter a response in transit, knows it.

**Duties.** A copy of a run, a start on an old store and repeated bytes or counts are tolerated if one party of the run is good: only one of its processes ever holds the run, and it is never corrupt or read, also later. A second start on equal count and bytes counts as a second holder, in the same process too. This holds for runs of key generation alone. In kind 1 pools and signers keep section J8 whole, so one machine signs for a party, under one count of starts, and a string that a copy stored never signs beside it. A lasting seed serves one description. A snapshot or an old store keeps it after its owner has erased it, and with a recording of round 1 it opens the seeds dealt to its party. So a read of one counts as a corruption for the life of the key. If all honest parties repeat, a coalition plants a key, and in kind 3 one party does. Builds or platforms that can compute unequal values give unequal bd. Reruns repeat each byte, the signature too, so a process with a fault, and a copy that resumes on another build or platform, counts as corrupt. No step tests the width of psi, which the vectors pin. Each string of step 13 stays secret, also with no certificate. A copy can store and certify a share that the machine which signs lacks, so a group names a kid and uses its key only once each party has loaded it there. The operator of that machine says so on the channel of the description, in a word that names kid and the party, under a key that the set-up lists and that no snapshot holds, and no word of the coordinator serves. The description holds no such key and no step tests this word. It speaks for the time at which it is given, and a later restore to a store from before step 13 loses the share, which nothing fills again. Copies pass the cap of (G1), and no code counts them. Each test on a secret string has no early exit, the own coin is secret until it has passed (G3), and the own sd and the op behind it until this sd has passed (G7). The verdict of (G12) may show, beside those of section K5.

| | more bytes sent | more bytes received |
|-|-|-|
| all kinds | $`64(N - 1) + 32N`$ | $`64N(N - 1) + 32(N + 1)`$ |
| kind 3, recentred; other classes | $`480(\ell + k)`$; $`192(\ell + k)`$ | $`N`$ times as many |

**Table 4.** Bytes beside version 2. In kind 3 a record has $`736(\ell + k)`$ bytes more, and an entry half as many again.

[The vectors](../code/glaze/keygen/vectors/formed.txt) follow section K7, with bd as 32 bytes of value 4. They pin cd for the rows 203 and 213 in each form and for row 221 in (3, 192), and three runs at 7 of 10: (2, 228) and (3, 192) on the list (211) with all sets, and (3, 228) on (201) with two. In kind 3 one line pins share and rest of party 0 in the set of the first 13 parties on row 212, and one all its rests on the list (211). Two lines on each of the rows 212 and 202 pin psi, at 4 bytes a value, and op of party 0, on the same seeds, with run as 64 bytes of value 7 and $`\rho`$ as 32 bytes of value 5. One line pins the two parts of U and pack(t) of steps 11 and 12 on row 212, under this $`\rho`$. There party $`l`$ has at place $`c`$, for $`x = c + 4096l`$, the values $`F = (7x + l) \bmod 64`$, $`V = (7919x \bmod 2^{20}) - 2^{19}`$ and $`I = 104729x \bmod q`$. The line on the key for tests serves the crate only. [A second file](../code/glaze/keygen/vectors/formed-long.txt) pins a run of (3, 192) on the list (202, 204) with two sets of two sizes. All parties run builds that pass both files.

## 6. Test vectors

Besides the vectors of key generation, described in section 5, this file has three files of vectors, which follow the conventions of [the vectors of the joined form](glaze-joined.md#9-test-vectors).

- [Level 228](../code/glaze/joined/vectors/glaze-joined-wide.txt) pins the record of row 207 in five forms, one call in bytes and a whole run. [The program of the joined form](reference/glaze_joined.py) checks them at this level too. It does not check the whole run, which no second program forms, or the proof on the key block, which a digest pins.
- [The bound form](../code/glaze/joined/vectors/glaze-joined-bound.txt) pins the first two rounds of a pool, one block and a whole run, at both levels. [Its program](reference/glaze_joined_bound.py) forms strings, nodes, gates, coins and seals.
- [The late form](../code/glaze/joined/vectors/glaze-joined-late.txt) pins a veil, one call, GridCheck and the centres on one rest of row 223, and whole runs on the rows 207 and 223. [Its program](reference/glaze_joined_late.py) runs the check, the veil and the tests on radius leaves.

The digests of whole runs, of signatures and of the replies in a block are checked by the crate only, and no second program computes the centres.
