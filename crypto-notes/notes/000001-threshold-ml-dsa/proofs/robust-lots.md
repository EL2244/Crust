# Tested batches: the dealing, its tests and its signers

This file defines the dealing that [Freshet's proof](freshet.md) refers to as "TB". One variant of Freshet, the sacrifice of paired nonces (Table F there), lifts its rounds 8 to 11 and their tables from this file. No nonce is used until the lots have been placed in batches, tested, listed under a salt and then tested again. The file goes through the conditions on a mixing matrix, the rounds, the two signers for which the nonces are meant, the inputs that each role accepts, what each dropped rule gives away, and a sketch of progress. [The page](../ideas/chain/robust-lots.md#security) gives the argument for unforgeability in sketch form.

Two constraints shape the rounds. A single false lot spoils a nonce mixed from few lots; a batch cannot be opened once one of its nonces has been answered. For this reason every batch carries test lines alongside its nonce lines, and the dealing checks them in three stages:

1. The parties test their shares of the test lines.
2. Batches that fail are listed under a fresh salt, with their lots opened and checked like spares.
3. The images of the remaining batches are tested again.

Nonces come only from batches that pass both tests. In *form A* the nonces serve Freshet's votes, and in *form B* a signer in three rounds. [The page](../ideas/chain/robust-lots.md) explains the idea. Steps and inputs refer to those of [Freshet](freshet.md) and [range keys](range-keys.md).

## 1. Rows

There are $`N`$ parties, $`f = \lfloor (N-1)/3 \rfloor`$, $`T = N - f`$ and $`D = f + 1`$. Slots $`\nu`$, the degree $`e = f + \nu - 1`$, lots, bodies, holds and the steps P1 to P6 are those of [Freshet's section 2](freshet.md#2-the-protocol). A *row* names $`n \le N`$ dealers, $`r`$ lots of each, and a matrix $`M`$ with $`nr`$ columns, entries $`0, \pm 1`$ and at most one nonzero entry for each dealer in a line. Its first $`k`$ lines form nonces, and its last $`r`$ lines are *test lines*. These have entries 0 and 1, and each column lies in exactly one of them. A *batch* is one use of a row. A deployment fixes its *values*: a byte of revision, $`N`$, the form, a list of rows with a cap $`n_b`$ on batches for each, the numbers of kept and spare lots and coins, bits $`b_w`$, the radius $`R`$ of [Challenge](../specs/nilas.md#3-shared-functions) and bounds for the tests. The digest $`\mathit{lid}`$ of the list of parties also hashes the values, so the name $`\mathit{sid}`$ of a session and each vouch name them. (Two radii would put two challenges on one nonce.)

The values also fix the widths $`\sigma_1, \sigma_2`$ of the two parts of a lot, with weights chosen so that $`\epsilon_{\rm tab} \le 2^{-77}`$, as in Freshet. No matter which dealers are honest, a row must hide its nonces, yet no party tests for this. Given a set $`\mathcal{H}`$ of $`n - f`$ dealers of the row, $`M_{\mathcal{H}}`$ is the matrix cut down to their columns, and $`S_{\mathcal{H}}^{-1}`$ is the block of $`(M_{\mathcal{H}}M_{\mathcal{H}}^{\mathsf{T}})^{-1}`$ on the first $`k`$ lines. Conditional on the test lines, the nonces then have covariance $`\sigma_p^2S_{\mathcal{H}}`$. Those who choose the values check three conditions for all such $`\mathcal{H}`$ and both parts $`p`$.

- $`M_{\mathcal{H}}`$ maps onto $`\mathbb{Z}^{k+r}`$, its integer kernel has a basis with largest singular value at most $`\sigma_p/12.2`$, and $`\sigma_p^2M_{\mathcal{H}}M_{\mathcal{H}}^{\mathsf{T}} \succeq 4I`$. These are the conditions of [mixed lots](../ideas/test-skipped/mixed-lots.md#extracting-short-nonces), with the test lines among the lines.
- The responses on all nonces of $`n_b`$ batches leave the key the widths $`\hat\sigma = (26;\ 7.5)`$ of [Freshet's Table 1](freshet.md#5-parameters-and-costs), from key lots of widths $`\sigma_s = (90.5;\ 40.5)`$. For the eigenvalues $`\mu_i(\mathcal{H}) \gt 0`$ of $`(\sigma_p^2S_{\mathcal{H}} - 4I)^{-1}`$, some $`\theta \gt 0`$ under each $`1/49\mu_i(\mathcal{H})`$ has $`175\ln 2 - n_b\min_{\mathcal{H}}\sum_i\ln(1 - 49\theta\mu_i(\mathcal{H})) \le \theta(1/\hat\sigma_p^2 - 1/\sigma_{s,p}^2)`$.
- In form A each nonce, given all others and the test lines, keeps the widths $`(6{,}693;\ 1{,}183)`$ of Freshet's last step: each diagonal entry of $`S_{\mathcal{H}}^{-1}`$ is at most $`\sigma_1^2/6{,}693^2`$ and $`\sigma_2^2/1{,}183^2`$.

In [our patterns](../code/calc/variants/_robust_lots.py), test line $`y`$ is built from lot $`y - a`$ of dealer $`a`$, modulo a divisor $`d`$ of $`n`$, in blocks of $`d`$ lots. This makes the matrix invariant under the cyclic shift of dealers, and one representative $`\mathcal{H}`$ for each orbit will do. Test lines that take the same lot of each dealer violate the first condition in these patterns, and with $`N = 25`$ such a row lets the key and a forgery be extracted from 25 responses.<sup>[measured on a toy](../code/calc/variants/robust_lots_toy.py)</sup>

## 2. The dealing

One session makes one key. It runs the rounds of [range keys](../specs/range-keys.md#3-key-generation-nine-rounds-ahead-of-need) with P1 to P5 as far as the echo of the plan in round 7, after which Q2 to Q4 occupy rounds 8 to 11. All uses of $`G`$ and all contexts or kinds of signatures, not excepting those of the base, bear the prefix "tested-a/" in form A and "tested-b/" in form B, where the nonces serve [the signer in three rounds](../ideas/chain/robust-lots.md#signing), and under them identity keys sign nothing else. Tables A to E give the inputs for each role, [read as the definitions say](../specs/definitions.md#descriptions-inputs-and-parameter-sets). There "RK" is short for the specification of range keys, and "Fr" for [that of Freshet](../specs/freshet.md). Rounds 1 to 11 happen once each and in order, and an image of memory never runs twice ([RK section 7](../specs/range-keys.md#7-duties-of-an-implementation)). No part of rounds 1 to 10 is stored or comes back after a restart, and in form B this goes for everything in a session, since a repeated answer by a party to a round, on another plan or list, makes for a view that fixes sums on the key. In form A, just two things return: the holding of round 11 and the record of votes (Fr section 7). In rounds 1 to 11 a failed test ends a party's participation, after which the party erases all shares and keys of the session. A host lets rounds 2 to 11, columns and requests to show through only when they come from the requester of round 1, who in form A is the named coordinator, and answers a repeat out of its cache (RK sections 3 and 7). This is in aid of progress and blame. In round 5 each party echoes its *counted dealers*, which number $`T`$ or more, come in ascending order and have all been found good. In round 7 it echoes the plan, which names $`P`$, distinct counted dealers in any order and in number not below the $`n`$ of some row, and $`K`$, the $`D`$ key dealers, members of $`P`$ in ascending order. The counted dealers, $`P`$, the list and the numbers of a table may be of any size inside the bounds given by their rows.

- Q1. *Layout.* The plan puts $`p`$ passing dealers in an order $`P`$, and the row it takes is the first with $`n \le p`$. With $`n_y`$ kept nonce lots, the number of batches is $`n'_b = \min(n_b, \lfloor p\lfloor n_y/r \rfloor/n \rfloor)`$. Batch $`\beta`$ gets places $`x = \beta n, \dots, \beta n + n - 1`$. Place $`x`$ points to entry $`x \bmod p`$ of $`P`$ and to the kept nonce lots $`r\lfloor x/p \rfloor, \dots, r\lfloor x/p \rfloor + r - 1`$ of this dealer, in the order left by the choice of spares, and the columns of dealer $`a`$ of the row go to place $`\beta n + a`$. So a batch has distinct dealers, and no lot is used twice. If the row of a plan has more dealers than $`P`$ has entries, $`n \gt p`$, a party refuses the plan. Skip this test and a short list of largely corrupt dealers fills a batch, bringing the key into the open.<sup>[measured on a toy](../code/calc/variants/robust_lots_inputs.py)</sup> $`G(\mathsf{spins}, \mathit{plan}, \beta)`$ attaches one rotation $`X^g`$ to each lot of the batch, to be used in all of that lot's lines. Line $`j \bmod k`$ of batch $`\lfloor j/k \rfloor`$ is nonce $`j`$.
- Q2. *First test* (round 8). A holder of the plan sends its share of each test line, the sum of its rotated points. A polynomial *fits* a line if it has degree at most $`e`$ and meets the shares of $`T`$ senders. A line *passes* if exactly one polynomial fits and its slots $`\mathbf{v}`$ meet the bounds on the largest coefficient and on the norm. The coordinator lists the batches with a line that does not pass.
- Q3. *The list* (rounds 9 and 10). The coordinator adds a fresh salt to the list, and each holder of the plan echoes $`\mathit{ld} = G(\mathsf{void}, \mathit{plan}, \text{list}, \mathit{salt})`$. (With no salt, senders on a second polynomial could, in a plan of 45 batches or more, pick a list by about $`2^{44}`$ hash calls on which a false lot passes the sums below, and true senders would be blamed: two sums pass it with chance $`(2/q)^2 \approx 2^{-44}`$, as in [range keys](range-keys.md), and 45 batches give $`2^{44}`$ lists that hold the batch of this lot.) A holder of $`\mathit{ld}`$ treats listed batches as void for good. It sends its shares of masters and key openings, and it runs P5 on the lots of listed batches, as if they were spares. The coordinator identifies a dealer or false senders by Table E.
- Q4. *Second test and table* (round 11). The coordinator unmasks the openings in each dealer's list, strips the pads and mixes the rotated images by $`M`$, modulo $`2^{b_w}`$. It leaves out each batch with a test line whose image $`\mathbf{w}`$ has $`\mathbf{w} - \mathbf{A}\mathbf{v}`$ outside the bounds. Nothing is opened for such a batch. A party forms $`[\mathbf{y}_j]`$ from its rotated points for each nonce $`j`$ of the table, and vouches.

**Table A.** A party, from its start to the plan.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| start | identity key, lasting secret, domain, list, values | trusted | from the operator, and from its store after a restart; the list passes RK section 1 and has $`N`$ keys, its own among them; each row meets the conditions of section 1 at the $`f`$ of this $`N`$, which no party tests; some row has $`n \le T`$; a dealer has under $`2^{14}`$ lots |
| | form A: the frame of signatures | trusted | 61 bytes, which $`\mathit{lid}`$ hashes and each role tests (Fr section 6) |
| | $`f`$, $`T`$, $`D`$, $`\nu`$, $`e`$, $`\rho`$, $`\mathit{lid}`$ | formed | from $`N`$, domain, list and values |
| 1, 2, 3; form A: columns, V4 | seed | trusted | from the caller; fresh, never repeated, erased after the step (RK and Fr section 7) |
| 1, 2 join | lives | as the base | RK rounds 1 and 2 |
| | terms | trusted | from the application, with the tests of RK round 2, or in form A those of Fr sections 2 and 6 for one key; the number of the attempt enters $`\mathit{sid}`$ and no vouch; the cap $`n_b`$ replaces the bound on $`L`$ |
| | $`\mathit{sid}`$ | formed | $`\rho`$, $`\mathit{lid}`$, lives and terms |
| 3 deal | flags, digests of keys, keys, signatures | as the base | RK round 3 |
| | lots, master, coins, rows of the locks | formed | counts and weights from the values, rows for each view of the terms; each from its own part of the dealer's stream |
| 4 check | flags, header, seal, parcel | as the base | RK round 4 and P3, where the test at degree $`f`$ covers coins |
| | digests | tested | one for each key lot and each coin; their hash stands in the sealed header; else the dealer is missing |
| 5 echo | salt | free | 32 bytes |
| | counted dealers | picked | rising; $`T`$ or more; each found good |
| 6 spares | tags | tested | the hold of its own deal, by RK section 2, as for each later hold |
| | spare and kept lots | formed | from $`G(\mathsf{spares}, \mathit{deal}, i)`$, for key lots, nonce lots and coins in this order; it sends what P5 lists and its shares of the openings of spare coins |
| columns, form A | padded values, tags | as the base | P4; once, after round 6; with no rows the party does not vouch |
| 7 echo | sum of key bodies | free | values under $`q`$ |
| | $`P`$ | picked | distinct counted dealers, in any order; some row has $`n \le p`$ |
| | $`K`$ | picked | $`D`$ rising members of $`P`$ |
| | row, batches, rotations, coins, $`\mathit{plan}`$ | formed | Q1, from the values, the deal, the sum, $`K`$ and $`P`$ |

**Table B.** A party, from the first test to the vouch.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| 8 test | tags | tested | the hold of its own plan |
| | lines | formed | the $`r`$ test lines of each of the $`n'_b`$ batches |
| 9 echo | list | picked | rising numbers under $`n'_b`$, or none |
| | salt | free | 32 bytes |
| | $`\mathit{ld}`$ | formed | from its own plan |
| 10 open | tags | tested | the hold of its own $`\mathit{ld}`$ |
| | what it sends | formed | shares of the masters of $`P`$, of the openings of the kept key lots of $`K`$, and of the seeds of lots in listed batches; for each dealer $`i`$ two sums over its lots in listed batches, with values from $`G(\mathsf{spot}, \mathit{ld}, i)`$ |
| show | dealer | picked | counted; the reply names it; a request may come again, and a refusal changes nothing |
| | round | picked | 6 or 10; the party has passed this round and not round 11; the reply names it |
| | lots | formed | for round 6 the spares of this dealer, for round 10 its lots in listed batches; salts and points of degree $`e`$ go for these only, beside the hashes of all leaves |
| 11 table | form A: seed | trusted | from the caller; fresh, never repeated, erased after the step (RK and Fr section 7) |
| | key openings | tested | $`D`$, in the order of $`K`$, each of 17 values under $`q`$ in one encoding; each gives the digest in its own copy |
| | numbers of nonces | picked | under $`kn'_b`$; they rise strictly, also across views with no nonce; each lies in a batch off its own list; this replaces the test on blocks in P6 |
| | form A: the rest of an entry | as the base | one entry for each view; the range of the shift; $`\mathbf{w}_1`$ is free |
| | form B: marks | free | 32 bytes each; entry $`j`$ serves index $`j`$; no more entries than indexes with coins |
| | $`\mathsf{pk}`$, $`\mathit{tab}`$, vouch | formed | as in P6, where $`\mathit{tab}`$ also hashes $`\mathit{ld}`$; the vouch covers $`\mathit{lid}`$, $`\mathsf{pk}`$ and terms, and in form A $`\mathit{tab}`$ |
| | what it keeps | formed | $`\mathsf{pk}`$, terms, $`\mathit{tab}`$, the table, $`[\mathbf{s}_1]`$ and each $`[\mathbf{y}_j]`$; in form A the seed for tags and the rest of the holding of P6; in form B $`\mathit{sid}`$, keys of links, and dealer, number, share and digest of each coin; it erases all else of the session in this act |

The bounds are 7 deviations on a coefficient and 1.12 times the mean on the norm, for each part. No party tests them, because safety does not depend on them. The coordinator finds all polynomials that fit a line by folding the shares by two secret combinations and then exhaustively searching the sets of erasures of [Freshet's section 5](freshet.md#5-parameters-and-costs). Since two such polynomials agree in at most $`e`$ points, a second one needs $`T - e`$ senders off the first (five at $`N = 25`$). Below that count, the search stops at the first polynomial. In [a toy](../code/calc/variants/robust_lots_toy.py) at $`N = 25`$, the line still passes with four such senders and is listed with five.

**Form A, the votes.** P2, P4, the shifts of P6, V1 to V5 and the rules of the chain do not differ from Freshet's. No party casts a locked vote before its round 11 is over, so each such vote is cast under holds of deal, plan and list.

**Form B, three rounds.** Locks play no part. A dealer also deals $`n_c`$ kept *coins* and some spare ones. A coin is an opening $`\mathit{op} \in \mathbb{Z}_q^{17}`$ at degree $`f`$ that comes with a digest $`G(\mathsf{coin}, \mathit{sid}, i, a, \mathit{op})`$ of 64 bytes. The plan arranges $`D`$ kept coins for each index, at the places of RK round 8, and the indexes with coins number $`\min(kn'_b, \lfloor pn_c/D \rfloor)`$. Index $`j`$ gets from the table a nonce, whose share we write $`[\mathbf{y}_j]`$, together with a mark on its $`\mathbf{w}`$. The duties are the ones in RK sections 6 and 7, minus the ledger. The cap $`n_b`$ and the second condition of section 1 stand in for it.

```text
Echo(j, w; approval)     mu from pk, ctx and M;  rd = G(request, tab, j, mu, w);  keep (mu, w, rd);  send N tags on rd
Coin(j, tags)            send the shares of the D openings of index j
Answer(j, tags, openings)
                         delta = G(shift, rd, openings), uniform on {-1, 0, 1}^1280;
                         (kappa, w1, ctilde, c) = Challenge(Dec(w) + A delta, mu);  send [y_j] + c [s1] mod q
```

During these steps a failed test sends nothing and changes nothing except that a hold stays, and any step may be repeated. In an honest run the coordinator asks, in turn, $`D`$ parties for openings and $`e + 1`$ for shares.

**Table C.** A party signs, stores and restarts.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| approve | index, $`\mathit{ctx}`$, $`M`$ | trusted | from the application, for one process, which a host files by $`\mathit{lid}`$, the party's number and $`\mathit{tab}`$ and never by $`\mathsf{pk}`$; $`\mathit{ctx}`$ has at most 255 bytes |
| Echo | $`j`$ | picked | after round 11; the approved index; in the table; not dropped |
| | $`\mathbf{w}`$ | tested | $`192b_w`$ bytes; it gives the mark of $`j`$ |
| | $`\mu`$, $`\mathit{rd}`$ | formed | from its own $`\mathsf{pk}`$ and $`\mathit{tab}`$; it has echoed no other $`\mathit{rd}`$ for $`j`$ |
| Coin, Answer | $`j`$ | picked | echoed; not dropped |
| | tags | tested | the hold of its own $`\mathit{rd}`$ for $`j`$, now or before |
| Coin | shares | formed | those of the $`D`$ coins of $`j`$ |
| Answer | openings | tested | $`D`$, in the order of the places of $`j`$, each of 17 values under $`q`$ in one encoding; each gives the digest that it kept for this place |
| | $`\mu`$, $`\mathbf{w}`$, $`\pmb{\delta}`$, $`c`$ | formed | from what Echo kept, these bytes and the values |
| drop an index | $`j`$ | trusted | from the host and never from a request, once the attempt is over (RK section 4); any $`j`$ is safe; $`[\mathbf{y}_j]`$, the coins of $`j`$ and the record of its echo go only in this act or at the end, and no later step serves $`j`$ |
| V1, V3 | proposal, notarization | as the base | Fr sections 3, 4 and 6; after round 11; key, nonce, entry and $`\mathit{tab}`$ are formed |
| V2, V4, at a receiver | votes | as the base | the same sections, under the recorded $`\mathit{tab}`$ |
| retire, form A | recorded $`\mathit{tab}`$, its own votes, the last $`N`$ views | as the base | Fr section 5 |
| end of the terms | height or epoch | trusted | from the application; it erases all of the session, and keeps the record of votes as Fr section 7 says |
| store | none | formed | in form A the holding, in round 11, and the record of votes (Fr section 7); nothing of rounds 1 to 10, and nothing of a session in form B |
| restart | holding, record of votes | as the base | form A only; Fr section 7; it serves only views whose recorded card names its $`\mathit{tab}`$, under the $`\mathit{lid}`$ that the party forms now |

**Table D.** Verifiers, roots, judges and the chain. Each but the client of a root takes list, domain, values and frame as a party does, refuses a list of another size, and forms $`f`$, $`\rho`$ and $`\mathit{lid}`$.

| Role | What comes in | Read as | Source and test |
|-|-|-|-|
| verifier | card | tested | $`f + 1`$ vouches of distinct listed parties, each of which passes under the context of this form, on its own $`\mathit{lid}`$; $`\mathsf{pk}`$ begins with $`\rho`$ |
| | terms, message, signature | as the base | RK section 5, or V5 and Fr sections 4 and 6 |
| approver of a root, form B | entry, clock | trusted | [the root's specification](../specs/nilas-root.md), with this design as a further kind; a root serves form B only |
| | card, terms | as the base | as a verifier, with the policy of the root; it approves in the plain format only, under `nilas-root/tested-b` |
| client of a root | root key, expected $`\mathit{lid}`$ and $`\rho`$ | trusted | from its operator |
| | certificate, message, signature | as the base | RK section 5, with this context |
| judge of a complaint | lives, terms, dealer, complainer, join, header, seal, parcel, seed | as the base | the judge of RK round 4, who repeats both degree tests and the root of P3; no other finding convinces a judge |
| chain, form A | card, retirement | as the base | Fr section 5, under the contexts of this form |

**Table E.** An honest coordinator. Each reply comes on an authentic link that binds it to process, round and index, once for each party (a showing once for each party and dealer) and at the length that the coordinator forms, and any other counts as not come. It *decodes* as RK section 2 says, and names a dealer only after the test place by place.

| Step | What comes in | Read as | Source and test |
|-|-|-|-|
| start | list, domain, values, frame, terms, in form A the number of the attempt; earlier names and doubts on this list | trusted | from its operator, with the tests that a party makes at its start: the list passes RK section 1 and has $`N`$ keys, some row has $`n \le T`$, a dealer has under $`2^{14}`$ lots, and the frame of signatures has 61 bytes, which $`\mathit{lid}`$ hashes (Fr section 6); names and doubts from its own record; it forms $`f`$, $`T`$, $`e`$, $`\rho`$, $`\mathit{lid}`$ and $`\mathit{sid}`$ |
| salts, order $`P`$, folds | none | formed | fresh and secret; the salt of the list is drawn after the replies of round 8 |
| 1 to 5 | lives, joins, dealings, verdicts | as the base | RK rounds 1 to 5 and P3 |
| 5, 7, 9, Echo | tags; form A: columns | free | relayed unread; nobody is identified |
| 6 | shares, sums, showings | as the base | P5; a spare coin that decodes to an opening which misses its digest identifies the dealer |
| 7, 9 | sum, $`K`$, list | formed | RK round 7; Q2 |
| 8 | shares of test lines | tested | Q2, without senders that it has identified, and with $`T`$ from $`N`$ |
| 10 | seeds, sums | tested | P5 on listed lots; round 11 waits until the seeds decode; for each dealer it keeps the first polynomial that the sums of $`2f`$ senders fit, and tests each later sum against it; while its decoding finds none, it asks each sender to show |
| | showings | tested | each names round 10 and this dealer; leaves and points give the root of this sender in the header that it forwarded; $`f + 1`$ or more such showings that lie on no polynomial of degree $`e`$ through the slots of the seeds identify the dealer; it keeps each showing, and reads it again once it keeps a polynomial |
| | parties that owe | formed | a listed party *owes* on a dealer of a listed batch if no sums of it have come, also if it never joined or never held the list, or if a showing that was asked has not come, unless its sums fit the kept polynomial; it gets no round 11 until it replies |
| | shares of round 8, again | tested | if all dealers of a listed batch pass, it takes the slots of the seeds off each test line, decodes at degree $`f - 1`$, and identifies the other senders if $`2f`$ fit; while $`T - e`$ or more parties owe on one of these dealers, not counting those identified for good, these senders are only *in doubt*: round 5 and round 8 leave them out until late sums or showings identify one of these dealers for its lots, by the first two rows of this round |
| | masters, key openings | tested | decoded, or it waits for more replies; an unmasked opening that misses the seed of a spare or of a listed lot identifies the dealer and drops each batch with a lot of it; a key opening that misses its digest identifies the dealer and ends the session, but while a doubt stands it still takes late sums and showings of this round |
| 11 | table | formed | Q4 and the shifts of P6, on bodies from the dealings that passed; in form B no more entries than indexes with coins; it publishes the table, and in form B each $`\mathbf{w}`$ |
| | vouches | tested | as a verifier (Table D) |
| Echo | index, $`\mathit{ctx}`$, $`M`$ | trusted | from its application |
| Coin | shares | tested | any $`D`$ whose opening gives the digest; else it decodes, and a decoded opening that misses identifies the dealer |
| Answer | shares | tested | it interpolates $`e + 1`$, adds $`\pmb{\delta}`$ and $`X^\kappa`$, sets the hint and verifies; else it asks all and runs the search of V4; nobody is identified |
| a later coordinator, form B | table, digests of coins | formed; free | a party takes them from its record; an outsider takes any and identifies nobody |
| | each $`\mathbf{w}`$ | tested | it gives its mark |

Some strings leave out a name. A tag names session and both ends through its key, and its step through the label of the digest. The digests of coins and key lots, and their hash, are public and name no receiver. A leaf names its lot by its position. A mark names nothing, as its one use is progress. A vouch names no session, because a card serves every reader.

## 3. What dropped rules give away

The order of Q2 to Q4 is also one of the rules. If a batch is opened after one of its nonces was answered, the key and a forgery can be had, and the same goes for two coins on one nonce, even if each honest party answers once.<sup>[measured on a toy](../code/calc/variants/robust_lots_toy.py)</sup> Masters and key openings are released only under the hold of the list, so no image can be seen before the list is fixed, and no lot is ever both shown and used. Working on images, the second test opens nothing and assigns no blame.

[A second toy](../code/calc/variants/robust_lots_inputs.py) tries out the moves of Table 1. In this toy the links, identity signatures and locks are ideal, the draws are rounded normals, degree tests are skipped and there are two batches at the most. In moves aimed at the key, values are linear forms for one root of the ring over a small field, and the rank of the view decides whether a sum on the key is revealed. There a share that a party does not hold is taken as zero once its test is dropped, and a header as empty in the deal. Nothing matches a digest or mark that the party does not have.

**Table 1.** Moves with three cheaters among ten (five among sixteen for the sizes of lists, and nine on the other list of Table D). "The key" says that the view fixes one sum on the key or more. Each row says what is revealed or passes with one of its rules dropped. The moves on radii, the digests in the header, coins, marks and signing, and those on Tables D and E, are in form B, and the others in each form that has the rule.<sup>[measured on a toy](../code/calc/variants/robust_lots_inputs.py)</sup>

| Table | Rule dropped | What is revealed or passes |
|-|-|-|
| A | the size of the list; $`\mathit{lid}`$ names the values (two radii, two matrices); digests give the hash in the header | the key |
| A | counted dealers were found good; the hold of the deal | the key |
| A | $`P`$ is distinct; it holds counted dealers; $`K`$ rises; $`n \le p`$ | the key |
| A | the row is formed (a row of cheaters, test lines on the same lot of each dealer); batches take nonce lots only | the key |
| A, C | spare coins are formed; the hold in Coin; the coins of this index | a challenge named before the request |
| A, B | one plan (three more plans, each with its round 8, before the list); one list (with round 10 again); the other rounds come once and in order (rounds 5 and 6 on a second deal) | the key |
| B | test lines are formed; rotations are formed; the hold of the list; the hold of the plan (one side plan, or three if $`\mathit{ld}`$ also omits the plan) | the key |
| B | seeds of listed lots only; points of listed lots only; a showing follows its round (6, 10) | the key |
| B | both holds; $`D`$ key openings; each gives its digest | a card on a key of the adversary |
| B | numbers under $`kn'_b`$ (far off, or on a part of a batch); they rise, also across views with no nonce; they lie off the list | the key |
| B | points and seeds are erased | the whole key, from one late read |
| C | no state returns after a restart (before the list, or in form B) | the key |
| C | the index is in the table, together with the mark; it is not dropped (one party drops it and echoes again); $`\mathit{rd}`$ names $`\mathit{tab}`$; one echo; the hold in Answer | the key |
| C | $`D`$ openings; by place; in one encoding; each gives its digest; the kept digests; the kept $`\mathbf{w}`$ | the key, and for encoding and digest also forgeries that a stock verifier accepts |
| C | the approved index; $`\mu`$ is formed | an index or a message served with no approval |
| host, C | rounds come from the requester; only the host drops; the mark | a session ended by one cheater; a burnt index |
| A, D | the own $`\mathit{lid}`$; $`f + 1`$ vouches, distinct, each passes; $`\rho`$; the size at party and verifier; values, contexts and the prefix of $`G`$ together | a card from another list, from cheaters only, from another domain, from a longer list, at a verifier of range keys |
| E | bounds of the first test; exactly one polynomial; the second test | spoiled nonces |
| E | identified senders are left out; the table is cut to the coins; vouches are tested | a true batch is listed; no honest vouch; the card fails |
| B, E | a showing names its round (with as many spares as listed lots); it names its dealer (two showings change places); sums read $`\mathit{ld}`$; showings give their roots; $`2f`$ senders fit; masters are decoded; a coin is decoded | a true sender or dealer is named |
| E | doubt (late showings, late sums, senders whose sums fit); a party with no hold of the list owes; senders in doubt stay in the count | true senders are named |
| E | no round 11 for a party that owes (late showings in a doubt, or while no polynomial fits); the first polynomial is kept; round 11 waits for the seeds; round 10 stays open in a doubt after a false key opening | true senders are in doubt for good after the late messages come |
| E | all senders show; test lines are decoded again; listed openings are compared; key openings meet their digests; digests of spare key lots are those of the seeds, together with one of the last two rules of the next row | nobody is named |
| E | digests of spare key lots are those of the seeds; their openings are those of the seeds; spare openings decode (with three late replies) | false key lots pass round 6, and the kept one ends the session in round 10, which names the dealer |
| E | spare coins meet their digests | false coins pass round 6, and one burns an index before the dealer is named |

Each move fails while its rule is in force. If only one of the three tests on spare key lots is dropped, false openings of key lots that match false digests still fail in round 6. A card of form B also fails at a verifier of form A without values, contexts and prefix, for it lacks $`\mathit{tab}`$. The toy finds no move for some rules, and those are left standing as premises: the locks of P4 need $`T`$ counted dealers, the second condition of section 1 counts $`n_b`$ batches, and all three work with a matrix in which a lot has one rotation. The encoding of key openings, the plan in $`\mathit{ld}`$ and the contexts, each dropped alone, stand in the same way. If $`K \subseteq P`$ or the bound on entries by coins is dropped, the digests of keys and coins stop the same moves, and a counted dealer outside $`P`$ reveals nothing.

## 4. Progress and limits

We take the premises of [Freshet's Theorem 2](freshet.md#4-progress): an honest coordinator, replies that arrive on time, applications of honest parties that give the same shape, and at most $`f`$ faulty parties, fixed at the start. For echo and coin in form B we take those of [Theorem P of range keys](range-keys.md#2-theorems). We set aside the small terms of both theorems, and the small chances that a false vector gets through the folds, or that a false lot gets through both sums of Q3 after the salt ($`f(2/q)^2`$ per session).<sup>sketch</sup>

- *If a line clears the first test, its slots are those of the polynomial that all honest points lie on.* The degree test places the $`T`$ honest points of each counted dealer on polynomials of degree $`e`$. Their sum fits as a result, and no other polynomial does. Counting the points that agree would not be enough: with $`N = 25`$ a dealer can shift its slots by a polynomial vanishing at nine honest points, after which eight accomplices make up a quorum on the short one.
- *A batch of true lots gets listed only when $`T - e`$ senders lie on a second polynomial, or when a true sum falls outside the bounds.* If P5 lets all its dealers through, the slots of the seeds and the $`T`$ honest shares of Q2 settle the true polynomial of the line, and none of the other senders lie on it. By Q3 the coordinator identifies senders on a second polynomial or holds them in doubt, or it identifies a dealer of the batch. Only cheaters owe; no true sender is therefore in doubt. Cheaters can pick seeds for a large norm, which makes a true sum miss the bounds more often, and nobody is identified for it.
- *A listed batch with a lot whose slots depart from its seed identifies the dealer.* The points of an honest dealer are true, and the $`T`$ honest showings convict a false one.
- *A lot whose error lies outside twice a test's bounds fails its line unless a second false lot of the same line cancels it,* for the line is the error plus a sum within the bounds. Two errors of half the modulus in each coefficient, of a polynomial or of a body, cancel without fail in any line where both appear, and nothing but spares catches such a pair. With half the modulus on every $`2^j`$-th coefficient, two errors cancel with chance $`2^{-j}`$ over the rotations.
- *The second test drops a batch whose lots, bodies, masters and openings are true only when a true sum falls outside the bounds.* A false body makes it drop the batch with nobody identified, and only spares and the lots of listed batches catch such a dealer.
- *In form A parts (a) to (d) of Freshet's Theorem 2 hold,* where a false master drops each batch with a lot of its dealer.
- *In form B an attempt ends within five rounds and gives a signature* unless a coin, a lot of the nonce or a key lot is false, or the sum misses the verifier's bounds.

Replies must come on time. When one honest party is late in round 8, the true polynomial is left with $`T - 1`$ honest senders. The short one can then be the only fit, and a false lot clears both tests while no one is identified. If the dealer's polynomial vanishes at one more honest point, which its degree allows, any honest party can be the late one, and it serves all test lines of the session. Unless another line lists the batch, no later step identifies anybody for this lot, so only spares limit the number of such lots in each session with a late party.<sup>[measured on a toy](../code/calc/variants/robust_lots_toy.py)</sup> When $`T - e`$ honest parties are late in round 9 or 10, or late with a showing, true senders can stay in doubt until those replies arrive, and forever if the late parties restart.<sup>[measured on a toy](../code/calc/variants/robust_lots_inputs.py)</sup> In this case a false lot passes P5. The doubt also stays if these parties leave the attempt, or if the coordinator restarts and so loses what it kept of round 10. This coordinator then leaves true parties out of later sessions, and $`f`$ silent cheaters stop them. If fewer than $`T - e`$ parties owe, more than $`e`$ honest sums fit, so the slots are true and each name holds. A false master, or false entries in a dealer's list of openings, surface only after the list, and cause each batch with a lot of that dealer to be dropped, which is the whole session when $`n = p`$. A false master identifies its dealer, and false entries do so only if one falls on a spare or on a lot of a listed batch. A catch convinces no one but the coordinator that decoded.

The limits of [Freshet](freshet.md#6-limits-and-attacks) (form A) and of range keys (form B) are inherited. For more than $`f`$ corrupt parties nothing is claimed, and at $`N = 3f + 1`$ any $`f + 1`$ of them can obtain the key. A copy that votes or echoes twice is one of the $`f`$, and reading an honest party once during the preparation gives $`f`$ corrupt parties the key and the nonces. With shares of degree $`e \gt f`$ in form B, a share that misses the response identifies no one, and $`f + 2`$ read states can give the key, as in Freshet. Corruption is static, and calls of the hashes are classical.

**Credit.** The dealing builds on the key generation of range keys and on Freshet's dealing. Its additions are the layout of lots into tested batches, the first test, the salted list and the second test. [The page](../ideas/chain/robust-lots.md#related-work) credits the earlier work on such tests and on the dealt coin of form B.
