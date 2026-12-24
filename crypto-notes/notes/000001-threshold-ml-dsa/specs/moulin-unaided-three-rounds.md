# Unaided Moulin in three rounds: specification

This specification sets down the three-round form of [unaided Moulin](moulin-unaided.md), the protocol that the [proof of this form](../proofs/moulin-unaided-three-rounds.md) and [adaptive corruption of other forms](../proofs/adaptive-other-forms.md) analyse. It defines the sets that Select returns, the added tests of check C1, the change to check C12 under late approval, the new check C15, the mask and lock seeds, the gate, the locks and the three online rounds, and states the byte rules they need. Just the differences from unaided Moulin are specified. Everything else is as in that protocol.

In unaided Moulin the masked check must run in a separate round, because the accept bit is a sum over cells that the opened $`v`$ alone selects. Three changes get rid of that round and shorten the first message, and for up to 50 signers they shorten the last message too: it takes 3,680 bytes and 66 for each signer, against 7,040.<sup>[computed](../code/calc/moulin/three_rounds.py)</sup>

1. Each party masks its part of $`\mathbf{w}`$ with a hash stream of a committed seed, and doing so fixes $`\mathbf{w}`$. The seeds are opened in round 1, through a gate that needs one common request.
2. The MAC of $`v`$ is sent with $`v`$, under a mask.
3. The cover gives way to locks. Each share of $`\mathbf{z}`$ travels under a hash stream of a second seed. A *lock* is a shared vector, zero on a true pass of its own test and uniform otherwise. The parties' seeds are added to it.

A lock may vanish only if the cell of $`r`$ is admitted. For any seven points, some polynomial of degree seven has those points as its only zeros, and its value depends linearly on shared powers of its argument. That is how one lock tests the cell number against seven cells and another tests the top four bits of that number against seven groups of eight cells. [Section 5](#5-narrower-dithers) brings in narrower dithers.

## 1. The two sets

For the mask $`r`$ of an attempt put $`\mathsf{cel} = \lfloor r/2^{37}\rfloor \lt 120`$, its cell, and $`\mathsf{oc} = \lfloor r/2^{40}\rfloor \lt 15`$, its *octet*. Octet $`h`$ holds the cells $`8h`$ to $`8h + 7`$. Both numbers are linear in the top bits of $`r`$.

**Select**($`v`$) returns a set $`\mathcal{J}_1`$ of cells and a set $`\mathcal{J}_2`$ of octets. All steps on $`j`$ are modulo 120.
1. Run $`\mathsf{Admitted}(v)`$. Let $`j`$ be the admitted cell whose successor is not admitted.
2. While $`j \bmod 8 \ne 7`$ and $`j`$ is admitted, put $`j`$ into $`\mathcal{J}_1`$ and lower $`j`$ by 1.
3. While $`\lvert\mathcal{J}_2\rvert \lt 7`$ and the cells $`j - 7, \dots, j`$ are admitted, put $`\lfloor j/8\rfloor`$ into $`\mathcal{J}_2`$ and lower $`j`$ by 8.
4. While $`\lvert\mathcal{J}_1\rvert \lt 7`$ and $`j`$ is admitted, put $`j`$ into $`\mathcal{J}_1`$ and lower $`j`$ by 1.

Put $`\mathsf{F}_1(X) = \prod_{j \in \mathcal{J}_1}(X - j)`$ and $`\mathsf{F}_2(X) = \prod_{h \in \mathcal{J}_2}(X - h)`$ over $`\mathbb{F}_P`$, where an empty product is 1. The accept value is $`b = 1`$ if $`\mathsf{F}_1(\mathsf{cel}) = 0`$, $`b = 2`$ if $`\mathsf{F}_2(\mathsf{oc}) = 0`$, and $`b = 0`$ otherwise. For each $`v`$ the two sets cover disjoint admitted cells, 55 to 63 in all. The walk starts where the noise $`E`$ has most of its mass, so the cells that it leaves out cost under 1% of the passes (0.9% on the small set, 0.3% on the large).<sup>[computed](../code/calc/moulin/three_rounds.py)</sup>

In $`\mathcal{F}_{\mathrm{sign}}`$, Release shows this $`b`$, and the response if $`b \ne 0`$.

## 2. The program of a batch

The task of such a batch has kind 4 in place of 2, so the session's name fixes the online form. The committee's key set fixes the dithers. The proof covers the standard key, so **C1** refuses kind 4 unless the key set is 0 or 3. One key may serve batches of both kinds. Put $`n_l = 2\lvert S\rvert + 2`$. **C1** also asks $`n_a \le 28`$ if $`\lvert S\rvert \gt 113`$. The cell bits, the cell row, the digit rows and the cover rows leave. In their place each attempt has the following.

- **Powers.** For both candidates form the powers 2 to 7 of $`\mathsf{cel}`$ and of $`\mathsf{oc}`$. For a value $`\mathsf{x}`$, Square runs on $`\mathsf{x}`$ in round 4, on $`\mathsf{x}^2`$ and $`\mathsf{x}^2 + \mathsf{x}`$ in round 5, and on $`\mathsf{x}^3`$, $`\mathsf{x}^3 + \mathsf{x}^2`$, $`\mathsf{x}^4`$ and $`\mathsf{x}^4 + \mathsf{x}^3`$ in round 6. The odd powers follow from $`2\mathsf{x}^{2k+1} = (\mathsf{x}^{k+1} + \mathsf{x}^k)^2 - \mathsf{x}^{2k+2} - \mathsf{x}^{2k}`$.
- **A mask** $`\phi \in \mathbb{F}`$ of three plain values, whose shares the party keeps after the final check.
- **Lock rows** $`(l, j)`$ for $`l \in \lbrace 1, 2\rbrace`$ and $`1 \le j \le n_l`$, each with a key $`\Delta_{l,j}`$ and nine masks. In this order they carry $`\mathsf{Ext}_j(\phi)`$, $`\mathsf{Ext}_j(\Delta)`$ for the first key $`\Delta`$ of the test row, and the powers 1 to 7 of $`\mathsf{cel}`$ ($`l = 1`$) or $`\mathsf{oc}`$ ($`l = 2`$) of the candidate in use.

**Openings.** Four entries of the engine's Table 6 change. Entry 22 runs over attempts, then candidates, then $`\mathsf{cel}`$ before $`\mathsf{oc}`$, then the arguments. The lock parts of entries 13 and 25 run over attempts, then $`l`$, $`j`$ and the mask.

| Entry | Round | Value | Mask | Count |
|-|-|-|-|-|
| 3 | 4 | first key, by the later key's stack, place and coordinate | later key | $`8{,}835 + (3{,}198 + 12n_l)n_a`$ |
| 13 | 4 | $`\Gamma'(\mathsf{m})`$; then $`\mathsf{Ext}_j(\phi)`$ and $`\mathsf{Ext}_j(\Delta)`$ | test row; lock rows | $`128n_a`$; $`4n_ln_a`$ |
| 22 | 4, 5, 6 | arguments of Square, in the order above, last in their rounds among square masks | square masks | $`4n_a`$, $`8n_a`$, $`16n_a`$ |
| 25 | 11 | $`E + r`$; then the powers, for attempts that are not void | test row; lock rows | $`n_a'`$; $`14n_ln_a'`$ |

**Layout.** The rules of the [engine](moulin-unaided-engine.md) hold with four changes. Test rows keep their stacks at the stride 1,067 in place of 1,363. Lock rows take three places each, after the product row, by attempt, $`l`$ and $`j`$, first in these stacks and then in further stacks of width 3, which have no pairs with copies. Each takes the next three places that no row took, also if they lie in two stacks. A mask ciphertext of a stack is never squared. An attempt has 959 square masks, and the values $`\phi`$ follow $`\mathsf{m}''`$ among the plain values, by attempt and then coordinate. Like $`\mathsf{m}''`$ they stand on the list in L5, so they mask no tie. Since $`n_l`$ depends on $`\lvert S\rvert`$, each size of $`S`$ has layouts of its own, and a party that keeps a layout across sessions also looks it up by $`\lvert S\rvert`$. All layouts that C1 admits keep the caps of L1.<sup>[computed](../code/calc/moulin/three_rounds.py)</sup>

## 3. Loading

Two draws join the table of coins, under the key named dither and on the digest after the final check. For attempt number $`a`$ of the batch, party $`i`$ draws a *mask seed* $`\mathsf{ws}^{(i)}`$ of 64 bytes (step mask-seed, number $`a`$) and a *lock seed* $`\mathsf{ks}^{(i)} \in \mathbb{F}^2`$ (step lock-seed, number $`a`$). It reads $`G(\texttt{mask}, \mathsf{sid}, i, a, \mathsf{ws}^{(i)})`$ as a commitment $`\mathsf{wc}^{(i)}`$ of 64 bytes and then a stream $`\mathsf{str}^{(i)}`$ of 1,536 words of 14 bits.

In step 1 of loading, Lift outputs $`\mathsf{rd}(\mathbf{w}^{(i)})`$ in place of Pack. The field on $`\mathsf{K}`$ keeps its pad, and two fields follow it, each over the attempts that are not void in rising order. The first lists the $`\mathsf{wc}^{(i)}`$. The second holds $`\mathsf{rd}(\mathbf{w}^{(i)}) + \mathsf{str}^{(i)}`$, padded by one stream $`\mathsf{zs}_i(\texttt{load-w}, \mathsf{dg}, \mathsf{lw})`$ and summed modulo $`2^{14}`$, at 1,536 words per attempt. A word modulo $`2^{14}`$ is read from two bytes of a stream. The sum for an attempt is $`\mathsf{dw}`$. The echoes of step 3 cover the lists and the sums. A ready attempt keeps $`\mathbf{y}^{(i)}`$, both seeds, all commitments, $`\mathsf{dw}`$, the test row, the share of $`\phi`$ and the lock rows.

## 4. Signing online

Requests, C12 and the digest are unchanged, and the online phase still draws nothing.

**The gate.** Number the places of $`S`$ from 0 by rising index. Place $`\mathsf{p}`$ *guards* the places $`\mathsf{p} + 1, \dots, \mathsf{p} + \lfloor(\lvert S\rvert - 1)/2\rfloor`$ modulo $`\lvert S\rvert`$, and for even $`\lvert S\rvert`$ each place $`\mathsf{p} \lt \lvert S\rvert/2`$ also guards $`\mathsf{p} + \lvert S\rvert/2`$. So each pair of parties has one guard. A party guards another if its place guards the other's, and hash inputs take the parties' numbers. Here and in round 1, $`\mathsf{dg}`$ is the digest at the start of the request. In rounds 2 and 3 it is the current digest, also under $`\texttt{hide}`$. If $`j`$ guards $`i`$, the *part* $`\mathsf{gp}_{ij}`$ is the first 32 bytes of $`\mathsf{PRF}(k_{ij}, \texttt{gate}, i, j, \mathsf{dg})`$, which each of the two computes on its own digest. The gate key $`\mathsf{gk}_i`$ is the XOR of the parts over all guards of $`i`$, or 32 zero bytes if it has none.

**Round 1: the seeds.** Send the seeds $`\mathsf{ws}^{(i)}`$ of the request's attempts, in rising order, XORed with the stream $`G(\texttt{gate}, \mathsf{dg}, i, \mathsf{gk}_i)`$, and then $`\mathsf{gp}_{ji}`$ for each $`j`$ that $`i`$ guards, by rising index. The coordinator forms all gate keys, removes the streams and lists the seeds. This round has no zero-share pad. **C15**, which each party makes after C2: for each $`j \in S`$ the listed seed gives $`\mathsf{wc}^{(j)}`$. A failure ends the request. Put $`\tilde{\mathbf{w}} = \mathsf{dw} - \sum_j \mathsf{str}^{(j)} + \mathsf{rd}(\bar{\mathbf{A}}\bar{\mathbf{y}}^{\mathrm{pub}}) \bmod 2^{14}`$. Run Pick, take the picks into the digest and erase each attempt that has no pick. If none is left, the request ends with no further message.

**Round 2: the scalar and its MAC.** Send four values for each attempt, by attempt, in one field that one stream $`\mathsf{zs}_i(\texttt{online}, 2, \mathsf{dg})`$ pads: the share of $`v`$, and then the check share of the test row at the returned value 0, less $`\phi^{(i)}`$. The check shares sum to $`\Delta v`$. Call the replies $`v'`$ and $`\tilde{\delta}`$, and run $`\mathsf{Select}(v')`$.

**Round 3: locks and response.** Put $`\delta' = \phi + \tilde{\delta} - v'\Delta`$. Row $`(l, j)`$ holds the element

```math
y_{l,j} = \mathsf{Ext}_j(\delta') + Y \cdot \mathsf{F}_l ,
```

with $`\mathsf{F}_1`$ at $`\mathsf{cel}`$ and $`\mathsf{F}_2`$ at $`\mathsf{oc}`$. It is linear in the row's masks. Let $`\delta^{(i)}_{l,j}`$ be the check share of this one row at the returned value 0. Let $`i`$ have place $`\mathsf{p} \ge 0`$ in $`S`$. For $`l \in \lbrace 1, 2\rbrace`$ and $`\iota \lt 2\lvert S\rvert`$ form

```math
\mathsf{lock}^{(i)}_{l,\iota} = \sum_{j=1}^{n_l} j^{\,\iota}\, \delta^{(i)}_{l,j} \;+\; \begin{cases} \mathsf{ks}^{(i)}_{\iota - 2\mathsf{p}} & \text{if } \iota \in \{2\mathsf{p}, 2\mathsf{p}+1\}, \\
0 & \text{otherwise.} \end{cases}
```

Send two fields. The first holds these elements, by attempt, $`l`$, $`\iota`$ and coordinate, padded by $`\mathsf{zs}_i(\texttt{online}, 3, \mathsf{dg})`$ modulo $`P`$. The second holds, by attempt, $`\mathbf{z}^{(i)}`$ plus 1,280 values modulo $`q`$ from $`G(\texttt{hide}, \mathsf{sid}, i, a, \mathsf{dg}, \mathsf{ks}^{(i)})`$, padded by one stream $`\mathsf{zs}_i(\texttt{online}, 4, \mathsf{dg})`$ modulo $`q`$. Erase the attempt. No reply follows.

**Coordinator.** It sums both fields. For $`l = 2`$ and then $`l = 1`$ it reads the sums at $`2\mathsf{p}`$ and $`2\mathsf{p} + 1`$ as the seed of the party at place $`\mathsf{p}`$, removes all streams and runs Assemble, until one gives a signature. Two failures look the same after a rejection and after a false $`v'`$ or $`\tilde{\delta}`$.

**Late approval.** The consent in C12 may be checked before round 3 in place of round 1, while attempts are still spent before round 1. The other tests of C12 stay there, the act that sends round 3 tests and spends the consent, and a step that finds none ends the request. Each party may choose this alone. A request notes whether round 1 spent a consent, and the last round tests one unless it did, also if the choice has changed since. One round then follows the consent, at a loss of 1.33 bits in the bound, or 1.35 bits for a key that serves both kinds of batch.<sup>[proof](../proofs/moulin-unaided-three-rounds.md#4-late-approval)</sup> [Table 2 of the proof](../proofs/moulin-unaided-three-rounds.md#4-late-approval) lists its inputs and tests, and it binds.

## 5. Narrower dithers

These dithers serve the four-round protocol as well as the three-round form. If the proof decides the outcome when $`\mathbf{w}`$ opens, as the [proof of the three-round form](../proofs/moulin-unaided-three-rounds.md) does, the whole dither may smooth $`\mathbf{w}`$. Condition 5 of the [signing layer](moulin-signing.md) keeps its split of $`\sigma_e^2`$ and its two levels, but asks that $`\sigma_e`$ smooths the lattice and only that $`\sigma_r \ge 100`$. The rows below replace those of its Table 2. The small set then serves up to 70 signers, near where the rates cross.<sup>[computed](../code/calc/moulin/three_rounds.py)</sup> For a key that serves four rounds alone, the bounds against quantum queries cover these dithers.<sup>[proof](../proofs/moulin-key-sets.md#2-the-theorems)</sup>

| | small | large |
|-|-|-|
| dither, first part | $`\mathsf{Chain}(20; 661 \cdot 2^{43})`$ | $`\mathsf{Chain}(20; 527 \cdot 2^{44})`$ |
| dither, second part | $`\mathsf{Chain}(19; 651 \cdot 2^{41})`$ | $`\mathsf{Chain}(19; 509 \cdot 2^{41})`$ |
| $`\sigma_e`$; $`\sigma_r`$ | 7,130, 1,391; 4,617, 301 | 9,182, 1,194; 7,988, 378 |

An attempt of the three-round form then signs with chance 0.575, 0.569, 0.522 and 0.487 at 3, 17, 67 and 128 signers.<sup>[computed](../code/calc/moulin/three_rounds.py)</sup>

## 6. What the variant gives up

- Rejected responses are hidden by a random oracle under a seed of 263 bits. Before a common request, $`\mathbf{w}`$ is hidden by a random oracle under a mask seed of 512 bits and, once that seed is sent, a gate key of 256 bits. In the four-round form the cover hides rejected responses with no assumption of its own, one-time masks hide $`\mathbf{w}`$ until round 1, and pads from the PRF hide it after that under split requests.
- The coordinator learns which lock opened, and no shared bit $`b`$ remains for a layer that identifies cheaters.
- For a key that serves batches of three rounds, the claim of unaided Moulin on a source that repeats and the lift of its bound to quantum queries are only [sketched](../proofs/moulin-unaided-three-rounds.md#6-other-adversaries). The sketch of the lift covers key set 0 and does not treat the narrower dithers.

## Appendix: bytes

The rules of the [protocol's appendix](moulin-unaided.md#appendix-bytes) hold, with these additions. An attempt's number has two little-endian bytes in the inputs under $`\texttt{mask}`$ and $`\texttt{hide}`$, and a lock seed enters as its six values modulo $`P`$, in one part of 33 bytes. The numbers 2, 3 and 4 in the online pads have one byte each. A word modulo $`2^{14}`$ is the 14 low bits of two bytes, low byte first. At loading, a party's entry in the list of commitments holds those of all attempts that are not void, in rising order. The reply to round 1 lists each party's seeds by place, and C2 applies to it. The gate stream is one stream over the request's seeds in rising order.
