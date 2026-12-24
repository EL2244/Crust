# Glaze with a tossed proof: specification

This file is the specification of the tossed form of [the joined form](glaze-joined.md). In the tossed form, the coefficients of the degree test and the positions that a proof opens are tossed by the signers. [The page](../ideas/test-hidden/glaze-tossed-proof.md) gives the reason why shorter proofs are adequate with such tossing. From there the sections take up the rows of the form, the argument of a block, the pool with Roots and the early toss, the signing steps Fix, Call, Open and Answer, and the obligations on the caller.

These steps fall within [the proof of the tossed form](../proofs/glaze-tossed-proof.md), for a dealt key or for a generated key on one description. [Corollary 4 on second committees](../proofs/glaze-lasting-second.md#4-proof-of-theorem-1) broadens that proof to several descriptions, for static corruption and classical queries, in versions 2 and 3 of key generation, under [premise (L) on seeds](../proofs/glaze-menu-descriptions.md#2-keys-beside-other-descriptions) and [the rule (H1) on names](../proofs/glaze-lasting-second.md#1-game-and-theorem), which hosts keep. These sections are the base for [the proof for the small pool](../proofs/glaze-small-pool.md) and for the specifications of [keys on groups](glaze-groups.md), [the lasting engine key](glaze-lasting.md), [the sized form](glaze-sized.md) and [the layout on squares](glaze-squares.md). [The joined crate](../code/glaze/joined) executes the steps as a form of its rows.

## 1. What changes

"Section J5" means section 5 of the joined form, and likewise for the other numbers. This file follows the joined form's conventions. Anything that this file does not mention, labels included, is as it is in the joined form. HT_name is the hash under the label glaze-tossed/name, and HT48 keeps 48 bytes of it.

| Where | Change | Here |
|-|-|-|
| J2, rows | the same rows, in the form *tossed* | 1 |
| J5, the argument of a block | another layout; a proof in two parts; coefficients and positions from tosses | 2 |
| J6, pool | Roots and the early toss come before List; a node holds a secret for the call | 3 |
| J7, signing | Fix, Call, Open and Answer in place of Prove and Answer | 4 |

A pool takes two more rounds, and a call two more. The key block and its proof do not change. [Table A of the proof](../proofs/glaze-tossed-proof.md#inputs) lists the inputs of all steps of this file, new or kept, and it binds. Its rows marked *no code* add no key, row or step to this file.

**The form.** In this form the record of a row is the record of J2 followed by the kind 4 and the level 192, in 8 bytes each. A list has one form. So the seed of a deal, each entry, sn, the task and each statement name the form, and a key signs in one form for life, under the duties of section 5. Prove refuses a key of this form, Fix refuses a key of any other, and no pool serves a key of another form. A key is dealt, or it comes from [key generation](glaze-keygen.md) in version 2 or 3. There the records in cd name the form, and no other byte does. A reader of a description, or of the record of [a key on groups](glaze-groups.md), forms cd for the plain and for the tossed form and takes the one that the bytes hold. An entry names its form and a kept pass serves one form, as in section 1 of [the file on forms](glaze-joined-forms.md), and on a recentred class the dealer tests the length of $`\mathbf{s}`$ as in J3. Version 4 refuses this form. Rows 140 to 149 take it too, with kind and level after $`h`$ and v, and a pool may take [a layout on squares](glaze-squares.md).

## 2. The argument of a block

A block has 55 rows of 15 places. A row takes its values at the points $`1, \dots, 15`$ and five random values at $`16, \dots, 20`$, so it has degree 19, and so has the blind. The five masks and the sent polynomials have degree 52. A column holds 15 + 5 coefficients and a mask takes four, the last of them 12 rows down. The 76 columns fill four layers of 19, so $`d_0 = 28`$. The tree has $`2^{13}`$ leaves, with the sixteenth power of 148483674554 as its root of unity $`w`$, and its cap has 256 nodes. Leaf $`p`$ has the point $`7^{1000003}w^{e}`$ with $`e`$ = 256 (p mod 32) + p // 32. The degree test has 9 polynomials, and a proof opens 10 positions.

**Places.** Place $`i`$ of J5's Table 4 keeps its number if $`i \lt 135`$ and takes $`i - 1`$ if $`136 \le i \le 825`$. The spare places 135 and 826 to 832 fall away, so 825 places are left, and place $`i`$ lies in row i // 15 and column i mod 15. The two factors of a product now lie 135 places apart. Entries, bits and their counts, ranges, the 434 constraints, the witness and the test of shortness are those of J5.

**Draws.** The stream of a block first gives the draws of J5 for a block (27 bytes, then the places from 132 to 832 that are no bit), and the eight values of the places that fall away are dropped. Then come 20 coefficients of the blind, five values for each of the 55 rows, 53 coefficients for each mask, less the mean of its values at $`1, \dots, 15`$, then, mask by mask, the overlaps, ten values for each of the 80 rows of the layers, and 9 masks of 29 coefficients. In step 5 of the proof the weights have degree 14, and the differences take the polynomial of degree 19 that is 0 at $`16, \dots, 20`$.

```text
gamma of (i, b), for the degree test  = 9 rows of 80 values Fp from HT_coefficients(str early, str ctx(i, b)), for the early seed of section 3
block digest     = H48_block-digest(str ctx, root, el(test)), with the test under gamma

First part:   steps 1 to 6 of J5's Proof on its transcript, with 52 coefficients of each Q_k, 5 x 76 values and 200 masked values;
                 the transcript is not read after the points are drawn
 wire:  leaf 267 | salt 32 bytes | masked y 70 | z + 2^25 in 26 bits each | later 133 | 215 bits | Q 5 x 52 | counter 32 bits
        | values 5 x 71, by point, with no first column of a mask | masked values 200                                   7,358 bytes
 m = HT48_first(str ctx, block digest, binding, first part)
Second part, at the sorted positions of section 4
 wire:  test 261 | columns 10 x 60 | nodes, 48 bytes each, at most 96                                 4,736 bytes and the nodes
```

Each part is a stream of bits of its own, with its unused bits last: one in the first part and four in the second. A verifier takes root, gamma and positions from its own memory. It forms the block digest from the kept root and the sent test, repeats the transcript on it, and makes the tests of J5 on $`\mathsf{z}`$, on the one counter and on the opening. It returns the block digest, the leaf digest and $`m`$.

## 3. The pool

The program, the pads, Toss, Link and the final check are those of J6. Two rounds come between the last round of the program and List, so a pool by kinds has $`n + 12`$ rounds.

```text
Roots:  HT_roots(the 64 bytes, sid, party) gives the early secret (32), the secret of Toss (32), the seed of the key block (32), nu (four draws
        below(P)) and B seeds of blocks (32 each);   the tree of each block is formed, and its cap is kept
        send (listed):  B roots, HT_early-commit(sid, party, early secret)                                                    48 B + 64 bytes
Early:  the own entry stands at the own place;   dg0 = the session's digest after the reply that lists the entries of Roots;   send (listed) the early secret
List:   each early secret opens its commitment;   early = HT_early(g, sn, dg0, all early secrets as one part)
        for each block:  the test under gamma and the block digest;   directions, leaves and their tree as in J6
            r = 32 bytes of HT_call-secret(str ctx, str seed of the block);   half = HT48_half(str ctx, block digest, root of the leaves)
            node = HT48_node(str ctx, half, HT48_call-commit(str ctx, r))
        send (listed) the entry of J6 on these nodes
then:   keep early, the own halves, the nodes of all members, and the roots of the T - 1 members before the party
```

## 4. Signing

A block passes through the states fresh, committed, bound, scored, fixed, called, opened and spent, and never goes back. Commit, Reveal and Score are those of J7. Fix refuses with no change of state, just as Prove does there, and Call and Open refuse a request of another length in the same way. Each of the four steps below then takes the state, so each later failure spends the block. For the wipe of the shares of a quartet (J7), Fix stands for Prove. The time of Fix may show the count of trials, the counts and places of second draws, the counter, and what follows from root, test, the matrix of the kept trial, the digest of the work and the points; it shows no other part of the proof.

```text
Fix(the request of Prove):  all tests of Prove;   binding as there;   the bytes of the call are formed as at Prove (J7, hedge step 4)
        form the first part and m;   send l and m;   keep the committed block with its masks, test and cap, r, the path and the first part;
        wipe the seed of the block, the pool's copy of the cap, directions, radii and the other nonces, also at a failure that spends the block;   such a failure, here or later, wipes the called nonce too
Call(all l, all m):  the own l and m stand at the own place;   all l sum to the link of the quartet
        view = HT_view(content, k, the packed scores, all l as sent as one part, all m as sent as one part);   keep it with all l and m, then send r and half
Open(r and half of each member, in the order of the set):  HT48_node(str ctx, half, HT48_call-commit(str ctx, r)) is the kept node of each member
        positions of the member with the number j = the first ten distinct words among 64 words of 13 bits, lowest bits first, in 104 bytes of
            HT_positions(sid, b, view, all r as one part, j);   fewer than ten for the party or a member that it verifies:  stop
        send the path of the leaf, the first part, and the second part at the own positions;
        keep the halves and the positions of the verified members;   wipe the committed block
Answer(for the T - 1 members before the party, the nearest first: the length (2 bytes) of what follows, path, first part, second part):
        each proof holds on the statement of J7's Answer, with l from the view and with the kept root, gamma and positions;
        its m is the member's string in the view;   HT48_half(str ctx, block digest, root from leaf and path) is the half of Open
        label = HT_label(view);   send the response of J7 under this label
```

| Step | Coordinator to party | Party to coordinator |
|-|-|-|
| Fix | as Prove | 70 |
| Call | $`12 + 70T'`$ (all $`l`$, then all $`m`$) | 80 |
| Open | $`12 + 80T'`$ | $`48d + \pi`$ |
| Answer | $`12 + (T - 1)(2 + 48d + \pi)`$ | $`640\ell`$ |

**Table 1.** Lengths in bytes, with $`\pi`$ the length of both parts: [16,350 on average](reference/glaze_tossed.py) and at most 16,702.

## 5. What the caller must ensure

Section J8 holds, with these additions. [The proof](../proofs/glaze-tossed-proof.md#6-rules-that-must-not-be-dropped) gives the reasons for the rules on forms, order and single use.

- A block fixes once, opens its secret $`r`$ once and only after its view is kept, opens its tree once and answers once. A copy that runs Call under two views lets the cheaters search for positions, and two openings of one tree reveal its secrets.
- A load that reads no digest takes only entries that were made for the form of its list, and a kept pass serves its own row and form only.
- The cap on prepared attempts counts a pool before its early secret opens. The count lies on disk and is never lowered. One count serves all sets and processes of the party under the key, and $`N - T + 1`$ such caps add up to at most $`2^{72}`$. For a key whose pools all run on the lasting engine key, at most $`2^{55}`$ starts of pools and set-ups by each party, over all its records, keep this cap ([proof](../proofs/glaze-lasting-bound.md#6-counts)).
- The early secret opens only after the party's own roots stand in the list, and List runs only after all early secrets have opened.
- Coefficients, positions, roots and nodes, and at Answer the shares of the link, the strings $`m`$ and the halves, come from the party's own memory and never from a request.
- A pool keeps 12,288 bytes of cap for each block in place of 24,576, 48 bytes for each block and member, 48 more for each block of the party and of a verified member, and the early seed. A block that is fixed holds about 100 kB until it opens.
- A cheater can stop a call after it has seen the positions, and nothing shows. A block whose call has stopped keeps its state and its memory until the caller retires it, by a rule on public values. The caller bounds such blocks.

## 6. Sizes and vectors

Table 1 gives the lengths of each step. [The vectors](../code/glaze/joined/vectors/glaze-tossed.txt) pin a record, coefficients, positions, a call secret and two whole runs, the runs by their digests, and one call at row 207 in the bytes that a verifier needs. [The test](../code/glaze/joined/tests/cases/tossed_vectors.rs) names the inputs. [A second program in Python](reference/glaze_tossed.py), written from this text on the program of section J9, forms the four strings and the key, sn, roots, early secrets, toss, ties and links of the call. It verifies the call from its bytes, tests the response for shortness alone, and prints what it leaves out. [The reference program](../code/glaze/joined/reference) forms both runs and the whole call, as in section J9. The overlaps, the points of a tree row and the order of values are those of [the commitment in section J5](glaze-joined.md#5-the-argument), at $`\mathsf{w} = 15`$, $`n = 5`$, $`q_0 = 10`$ and $`n_{\rm c} = 19`$.
