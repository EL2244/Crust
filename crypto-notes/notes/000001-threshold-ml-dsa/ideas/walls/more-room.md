# More room from small changes to the verifier

Here we look at what a group would gain from a few lines of change to ML-DSA-65's verifier, and at how much of the standard's security proof each change preserves. The starting points are [the open commitment](../test-hidden/open-commitment.md) and [local nonces](local-nonces.md).

Most of our signers are held back by a single constant in the stock (unmodified) ML-DSA-65 verifier, which allows a signature to set no more than 55 hint bits. The constant bounds the width of the noise hiding the key's second part. With narrow noise, a group needs many attempts before one of them passes. Nowhere does ML-DSA's security proof make use of this limit. If a verifier demanded only what the proof requires, it could accept noise almost five times wider, with signatures 515 bytes longer. A classical forger would still be up against the lattice problems that underlie ML-DSA-65.

We study a sequence of such changes, labelled steps 0 through 5. None of them is FIPS 204, since ML-DSA.Verify rejects every signature they produce, and so none achieves our goal of a stock verifier. The sequence is there to answer one question. Which of our lower bounds are due to lattices, and which to the format of the standard? It turns out that the format weighs most heavily on designs with local tests, and that every lower bound retains its form.

## The proof's instance and the hint grid

We focus on a single coefficient, and on a group that opens its commitment $`w`$. Opening means publishing $`w`$ and hashing the cell of a fixed grid that contains it. Every signer's nonce is in two parts. The first hides $`c\mathbf{s}_1`$ in the response $`\mathbf{z}`$, which is included in the signature. The second hides $`c\mathbf{s}_2`$, and with it makes up the *second response*, which the signature leaves out.

From the signature and the public key, the verifier derives a value $`v`$ close to $`w`$. The *gap* is the distance between $`v`$ and $`w`$. It is made up of the second response and $`c\mathbf{t}_0`$; here $`\mathbf{t}_0`$ denotes the low bits dropped from the public key. From $`v`$, a hint has to lead back to the cell that was hashed. FIPS 204 uses one-bit hints, each selecting the nearest or the second nearest cell centre. Because the second nearest centre is no more than one cell away, a hint has a *reach* of $`2\gamma_2 = 523{,}776`$, one cell width.

In the proof, a forger is allowed this reach on every one of the 1,536 coefficients. To it the proof adds $`49 \cdot 2^{12} = 200{,}704`$ for $`c\mathbf{t}_0`$, which is invisible to the verifier, plus one unit for the wraparound at $`q`$. In total the three terms come to 724,481. The lattice instance to which the proof reduces is the one defined by that box, with no coefficient of $`\mathbf{z}`$ or of the gap above 724,481. No grid of cells enters this instance.

An honest group falls well short of this box because of two losses:

- The cap of 55 hints. The $`c\mathbf{t}_0`$ term, with nothing else added, uses 39 of them on average.
- A commitment off the centre of its cell. Since $`w`$ can sit half a cell from its centre, only half the reach remains for the gap.

The first loss disappears with a *bitmap*, which gives every coefficient a free hint bit. As for the second, the residues are split into 64 cells rather than 16, and a three-bit hint selects one of the eight closest centres. Those centres are at most four cells from $`v`$, and each cell has a quarter of its former width, which brings the reach back to $`2\gamma_2`$. The difference is that $`w`$ is now no more than an eighth of the reach from its centre, leaving seven eighths of it to the gap.

The forger's task remains ML-DSA's problem, because the published SelfTargetMSIS problem hashes an arbitrary vector and has no grid of cells in it. Hence a forgery under the finer grid solves that problem at an unchanged bound. Between problems, the reduction uses the steps of [Lemma 1](../../proofs/ladder-lemmas.md#from-a-key-only-forgery-to-the-lattice-problems) and [Lemma 10](../../proofs/ladder-lemmas.md#bridges-to-the-published-problems-and-to-the-standard). None of these steps reads a count of hints. A hint moves by no more than the reach plus one,<sup>[computed](../../code/calc/variants/more_room_format.py)</sup> and the solver answers a hash query on a list of cells with a query to the problem's oracle at the vector of the cells' centres. The argument models the hash as a random oracle and applies to classical queries.<sup>sketch</sup>

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/side-more-room-dark.svg">
  <img src="../../figures/side-more-room.svg" width="640" alt="Four lines of residues around the cell centre that the hash reads. The shaded box is the reach of a hint, and ticks are edges of cells. Under 55 hints the gap must mostly stay inside one cell. With a bitmap it may fill the box, but a wide cell pushes it off centre. Finer cells centre it in the same box, and a longer key widens the box by a third.">
</picture>

**Figure 1.** A single coefficient whose $`w`$ sits at the edge of its cell. Shading marks the reach of a hint. The lines show, top to bottom:

- the unmodified format, in which the gap has to stay mostly within one cell;
- a bitmap, which opens up the reach but keeps the gap off centre;
- finer cells, which put the gap in the middle of that same reach;
- a key with fewer low bits dropped (step 3b below), where the smaller $`c\mathbf{t}_0`$ term lets the reach widen by a third.

Every drawn width has a pass probability of 0.97. The exception is the top line, which has the stock width under *steering*, meaning that the noise is shaped to keep the hints within the limit. The figure is computed by [a script](../../code/calc/variants/more_room_format.py).

## The modified formats

Four numbers make up a *format*:

- the number of low bits dropped from the key;
- the number of cells;
- the number of values a hint can take;
- the bound on $`\mathbf{z}`$.

When hints are single bits, a format may also cap how many of them there are. Each successive step changes a few of these:

- **Step 0** is FIPS 204, with 13 dropped bits, 16 cells and one-bit hints, no more than 55 of them.
- **Step 1** swaps the 55 hints for a bitmap.
- **Step 2** introduces finer cells, with either two-bit hints on 32 cells or three-bit hints on 64.
- **Step 3** drops only 10 low bits of the key, enlarging it from 1,952 to 2,528 bytes. Step 3a retains the 55 hints, while step 3b uses three-bit hints on 48 cells.
- **Step 4** is the limiting case of finer cells. All of $`\mathbf{w}`$ is hashed, and the gap itself is sent in the signature as a second response. A lone signer whose nonce, like the standard one, has no second part must not use step 4. Its gap contains $`c\mathbf{s}_2`$ and $`c\mathbf{t}_0`$ unmasked by noise, and the key can be computed from one signature.
- **Step 5** is step 3b with the bound on $`\mathbf{z}`$ raised to 724,480. A lone signer at this step must widen the box its nonce is drawn from to suit this bound, and the tests on $`\mathbf{z}`$ and on the hashed cell must still come before any release. Otherwise, values that cross an edge carry information about $`c\mathbf{s}`$, the shift the key contributes to the nonce. The wider box and the rule that draws from it are fixed publicly with the format, since two builds that draw from one seed at two radii give the key away.<sup>[measured](../../code/calc/variants/more_room_inputs.py)</sup>

Only the hints differ in steps 1 and 2. Step 3 alters the key, step 4 the hashed input, and step 5 the bound on $`\mathbf{z}`$.

The benefit of each step is a smaller $`b_0`$. In any design, the rejection test has to hide the shift $`c\mathbf{s}`$ added to the nonce by the key. $`b_0`$ measures the length of that shift in standard deviations of the whole nonce. Because a design is free to shape its key, and a shorter key leaves less to hide, $`b_0`$ is computed for the shortest key that remains hard. Widening the nonce reduces $`b_0`$, which in turn reduces how many *attempts* (pairings of one nonce with one challenge) a group must make to produce a signature.

For every step, Table 1 lists the sizes of the key and the signature, the widths of $`\mathbf{z}`$ and of the second response, $`b_0`$, and the security cost. Widths are standard deviations per coefficient, set so that the response stays within its bound with probability 0.97. Security occupies two columns, both counted in bits of a lattice problem. One is for the problem underlying a forgery. The other is for the problem underlying a second signature on an already signed message (strong unforgeability, the *strong form*). An entry "kept" means the argument arrives at the same published instance, with the same bound, as for the unmodified verifier. For the strong form, consider two signatures on a single message sharing one challenge hash. Barring a collision, they name the same cells. Because distinct hints name distinct cells, the two responses differ, and their difference is a solution to MSIS at twice the bound on $`\mathbf{z}`$ and twice the move of a hint.<sup>sketch</sup> An entry "classically" rests on a sketched argument, which reaches that instance only in the random oracle model, for classical queries. Step 2 occupies two rows, one for hints of two bits and one for hints of three.

| Step | Change | Key; signature | Forgery instance | Strong form | Widths of the two responses | $`b_0`$ |
|-|-|-|-|-|-|-|
| 0 | none | 1,952; 3,309 | 186 bits | 176 | 124,000; 24,500 | 0.0203 |
| 1 | a bitmap, no limit on hints | 1,952; 3,440 | kept | kept | 124,000; 73,900 | 0.0104 |
| 2 | hints of 2 bits on 32 cells | 1,952; 3,632 | kept, classically | kept | 124,000; 104,500 | 0.0085 |
| 2 | hints of 3 bits on 64 cells | 1,952; 3,824 | kept, classically | kept | 124,000; 116,400 | 0.0080 |
| 3a | 10 dropped bits, 55 hints | 2,528; 3,309 | tighter, 194 | kept | 124,000; 28,000 | 0.0187 |
| 3b | 10 dropped bits, 3 bits on 48 cells | 2,528; 3,824 | kept, classically | 168 | 124,000; 156,700 | 0.0068 |
| 4 | a second response, all of $`\mathbf{w}`$ hashed | 1,952; 7,088 | kept, classically | kept | 124,000; 121,600 | 0.0078 |
| 5 | 3b, and $`\mathbf{z}`$ up to 724,480 | 2,528; 3,984 | kept, classically | 167 | 171,400; 156,700 | 0.0059 |

**Table 1.** The steps. Sizes are in bytes. Bits are core-SVP costs by the formula of the Dilithium specification, and key recovery costs 181 to 182 bits at each step. Where hints are limited (steps 0 and 3a), the second width is steered, and passes as often as 24,500 does at step 0. Computed by [a script](../../code/calc/variants/more_room_local.py).

The second width is the column that matters most. The bitmap alone triples it, and hints of three bits bring it near the width of $`\mathbf{z}`$. The 515 bytes quoted at the start are the difference between step 2 with three bits and step 0.

Step 3a shows that more bits of the key help little while the limit of 55 hints binds. The second width grows only from 24,500 to 28,000, and a key with all of $`\mathbf{t}`$ gives under 1% more width than these three further bits do. The forgery instance of step 3a is tighter than the stock one, at 194 bits. The same bits are better used to widen the reach (step 3b): there the term for the low bits shrinks eightfold, and the hint takes the room that this frees under 724,481.

Step 4 gains only 4% of width over hints of three bits, and costs 3.3 kB more. Step 2 is therefore the last step that keeps a stock key and, classically, all three instances (MLWE, SelfTargetMSIS and MSIS), at a small cost.

The first steps need not even lengthen the signature. An ideal code spends only the entropy of the Gaussian $`\mathbf{z}`$ and of the hints. With such a code, step 1 takes 3,182 bytes and hints of two bits take 3,293, both under a stock signature's 3,309.

The table also indicates when a design can be based on [rung 2](../ground/assumptions.md#the-rungs), ML-DSA-65's published lattice problems, as opposed to rung 3, MLWE at other distributions or sizes. At step 0 the second width is a fifth of the first. The shortest hard key is then wide in $`\mathbf{s}_1`$ and narrow in $`\mathbf{s}_2`$. Such a key is not the one in the standard, and its security is a question of MLWE at other distributions. When the two widths are close to equal, the shortest hard key is the standard key itself, and there is nothing to gain from [rebalancing](../test-split/rime-shorter.md) width between the two parts of the key. In some designs the hidden *piece* (the part of the key not known to the corrupt parties) is a full stock key. An example is [Rime](../test-split/rime.md) when no group holds [estimates](../test-split/rime-wider.md), which are noisy sums of the pieces that several parties hold in common. Such a design is then back on the lattice problems published for ML-DSA-65, with nothing given up. Other designs reach rung 2 with a wider Gaussian key, of width 6 in each part; [Rime on a ramp](../test-split/rime-wider.md#a-ramp-key-under-an-honest-majority), [the all-live signer](../test-split/all-live.md) and [Glaze](../test-hidden/glaze.md) are examples. This wider key [lifts](../../proofs/sums.md#3-from-a-gaussian-piece-to-ml-dsa-65s-own-instance) to the ML-DSA-65 instance itself<sup>proof; its use in these designs under the new formats is a sketch</sup>, losing at most 0.3 bit for one key<sup>[computed](../../code/calc/security/ladder-sums-lift.py)</sup>, and these designs spend bytes on it.

## The reserve in the Dilithium proof

The extra room is drawn from a margin between the proof's instance and the verifier. In sections 6.2.1 and 6.4, the [Dilithium specification](https://pq-crystals.org/dilithium/data/dilithium-specification-round3-20210208.pdf) points to three respects in which the instance in its proof allows a forger more than its verifier does:

- Few hints get past the verifier.
- The low-bits term, 200,704, is included only to make the reduction go through.
- The bound on $`\mathbf{z}`$ is lower than 724,481.

The specification claims nothing for this *reserve*. Steps 1, 3b and 5 spend its three parts successively, and steps 2 and 4 spend no more of it than step 1 does.

It follows that two statements are both true. Nothing changes in the proof's instance. But a step that spends the reserve puts more of the instance's box within a forger's reach than the stock verifier does. Forgery can then become easier, as far down as the cost of the instance. The specification's claim goes no further than that.

## Effect on designs and lower bounds

A signer that opens its commitment can adopt the wider bounds a format allows by changing little:

- it marks the format in the first byte of the message;
- it does without steering;
- it rounds its commitments to 6 to 10 bits, down from 10 to 12;
- it switches to wider nonces.

Each design then gains according to how its cost grows with $`b_0`$.

### Local tests

Local tests gain the most. Under [local nonces](local-nonces.md), signers draw their nonces independently and each tests its piece of the key. When all signers except one are corrupt and the proof is [key-free](../../terms.md#key-independent-simulation), meaning that it samples accepted responses using only public values, the number of attempts has a lower bound of $`\exp(7.37 T^{1.5} b_0)`$ ([the bound for key-free proofs](../../proofs/lower-bounds/reject-gauss.md#the-bound)). With the plain rejection rule, and a proof that holds for every challenge, the constant equals 9.8 for 3 signers and 10.2 for 17.<sup>[computed](../../code/calc/bounds/reject-gap-shaped.py)</sup> The exponent contains $`b_0`$, and steps 1, 2 and 5 divide it by 2 to 3.4, which moves the curve as a whole. For the stock verifier the lower bound tops 100 attempts at 10 signers. With steps 1, 2 and 5 that mark is crossed at 16, 19 and 23 signers. For 17 signers the bound drops from 60,000 attempts to 21 (Table 2). For each format at its best widths, with no steering and under a model of the hints, it decreases from 5,300 (the proof's figure is 5,000) to 47, 23 and 10 at steps 1, 2 and 5.<sup>[computed](../../code/calc/variants/more_room_local.py)</sup>

| | Step 0 | Step 1 | Step 2, hints of 3 bits | Step 5 |
|-|-|-|-|-|
| Attempts per signature, at least | 60,000 | 259 | 68 | 21 |

**Table 2.** The lower bound for local tests at $`T = 17`$, with all but one signer corrupt and a key-free proof, at the widths of Table 1. It is read on the estimated curve of hardness and rounded down. Computed by [a script](../../code/calc/variants/more_room_local.py).

Using [Rime](../test-split/rime.md), seventeen of seventeen parties could then sign without MPC, on the same instances as ML-DSA, against classical attackers and static corruption. The idea is unproved.

### Glaze

The exponent of [Glaze](../test-hidden/glaze.md) is linear in $`T b_0`$. Hence its attempts fall off fast over the steps. That leaves the cost set by the proof of each score, a signer's local part of the scalar that the joint test reads, at [56 kB](../../benchmarks/designs/glaze.md#security192-log-n13-queries27) with the leaf that it opens. The wider bounds do not shrink the proofs that check each signer's inputs, and most of what a signer receives is the others' proofs. [Pingo](../test-hidden/pingo.md) runs the same test but checks the scores on shares, and so sends no such proof.<sup>sketch</sup>

### Moulin and Frazil

[Moulin](../../terms.md#majority), keeping its present nonce, gains under a half. For a given engine and nonce, an attempt at [Moulin](../test-hidden/moulin-unaided.md) is the same size in all the formats, and the format alters only how likely that attempt is to sign. Taking 17 signers and the stock verifier, an attempt signs with probability 0.58 in [packed](../test-hidden/moulin-packed.md) and [helped Moulin](../test-hidden/moulin-helped.md) and 0.57 in unaided Moulin; hence no step saves more than 43%.<sup>[computed](../../code/calc/atlas/own-verifier.py)</sup> [Frazil](../test-hidden/frazil.md) likewise puts its bytes into a secret nonce, and its gain is just as small.

### Keys with a capped lifetime

Capped keys last longer. Designs that skip the test ([Nilas](../test-skipped/nilas.md) is one) must retire a key before its leaks accumulate. Within a budget $`B`$, the responses disclose each part of the key behind noise whose width is its nonce's width divided by the root of $`B`$ ([Lemma 4 of Nilas's proof](../../proofs/nilas.md#4-lemmas)), and a key is retired when what is left hidden gets too narrow. Under ML-DSA-65's published problems each part must have a fixed width, and the lifetime is then governed by the square of the narrower noise. If MLWE at other distributions is admitted, the widths can differ, and the lifetime goes about as the product of the two.<sup>sketch</sup>

Against the strongest designs on the stock verifier, the changes help the least. When the key holders are all online and cheaters are few, the gain is smallest, since Frazil and Pingo on teams send little there already. The gain is bigger where holders are absent or more of them cheat.

### Lower bounds

The lower bounds keep their shape.

- The exponent $`T^{1.5}`$ stays. For three-bit hints and the widths in Table 1, [the bound](../../code/calc/variants/more_room_local.py) is 68 attempts with 17 signers and 1,900 with 25.<sup>computed</sup> A group of 67 signers remains well out of reach.
- The number of [pieces](../../terms.md#piece) stays binomial: if the key is a sum of whole pieces (short summands), any 17 of 25, with 16 corrupt, need [735,471 pieces per party](../../proofs/lower-bounds/short-shares.md#4-whole-pieces). Masks still hide cheaters.
- A flooding key uses no test and adds noise wide enough to drown the shift. Its signatures must still be counted: $`2^{64}`$ of them would need responses far wider than step 5 permits.
- The rules of [two published two-round signers](../../proofs/room-for-two-rounds.md), written for those signers' own verifiers, still need at least 4.5 times the room that these formats leave for $`\mathbf{z}`$.<sup>[computed](../../code/calc/variants/more_room_capped.py)</sup>

Flooding earns its keep at the opposite extreme, where a verifier has a wide modulus. Leaving tags out, [*Threshold Raccoon*](../../benchmarks/published.md#raccoon-t) sends 60 kB at any $`T`$ up to 1,024 with $`T - 1`$ corrupt, for $`2^{64}`$ signatures at 192 bits, under MLWE at other parameters. Its signatures are five times the length of those in step 2. Both the short signature and the forgery instance of ML-DSA-65 survive in the modified formats, although Glaze's key in them is built on MLWE at other distributions.

## Limits

- No step is ML-DSA. The proofs now end at ML-DSA's lattice problems and no longer at its unforgeability, so no design's security reduces to the standards themselves any more, not even that of the *cores* (the distribution of the signature itself) of Moulin and Graupel. For steps 2, 3b, 4 and 5 the link to the published problem depends on the random oracle model, and for quantum queries we have no proof of it. [Lemma 10 on the bridges](../../proofs/ladder-lemmas.md#bridges-to-the-published-problems-and-to-the-standard) deals only with the standard's grid, so on a finer grid the problem is then an independent assumption.
- The message must contain a byte that names the format. Otherwise anyone can re-encode a stock signature, whose hints form a list, as a bitmap, and strong unforgeability fails for a party that accepts both formats. The byte does not close the way back: a bitmap with at most 55 hints, re-encoded as a list, is accepted by the standard's internal verifier on the same $`\mu`$. The byte has a second role, which is to protect the key. A signer that computes its nonce from the message and signs under two grids that use the same byte answers two challenges with one nonce and loses its key.<sup>[measured](../../code/calc/variants/more_room_inputs.py)</sup> If their nonces are taken from the message without the byte, or from a $`\mu`$ that a caller supplies, signers in two formats lose their keys the same way.
- The numbers of a format come from one public table, fixed once for all keys, with one format for each byte. A verifier takes the bytes that it accepts for a key together with the key, and never takes a byte's numbers from the sender of a signature; otherwise anyone forges. A group fixes one format with its key and keeps it for the key's life. The byte enters the identifiers of key generation, resharing and each session, and each party derives widths, scales and caps from its stored byte and from no request. If a request can name the parameters under which a Rime signer commits, one response gives the key. On narrow toy parameters, a capped key whose requests name the format fell after a few hundred responses, and after a key generation that omits the byte, or a resharing into another format, the rate of accepted attempts depended on the key.<sup>[measured](../../code/calc/variants/more_room_inputs.py)</sup>
- A signer hiding $`\mathbf{w}`$ must not apply the test to the fine cells. The standard's test on the low bits succeeds once in a hundred on 64 cells. A test kept instead at the margin of the 16 coarse cells would let one see on which side of a fine edge $`c\mathbf{s}_2`$ fell, given that $`\mathbf{w} - c\mathbf{s}_2`$ is public. Such signers have the option of hashing coarser centres: the signer hashes the nearest of a few centres of the grid, tests that $`\mathbf{w} - c\mathbf{s}_2`$ lies at least $`\beta`$ (the bound on a coefficient of $`c\mathbf{s}_2`$) inside the cell of points nearest to that centre, under one fixed rule for ties, and rejects if no hint reaches the centre. With coarser centres, a solitary signer signs with probability 0.28 at step 2 and 0.40 at step 5; the figure on the stock verifier is 0.20.<sup>[computed](../../code/calc/variants/more_room_coarse.py)</sup> [Gyre](../test-opened/gyre.md) hides $`\mathbf{w}`$. Just like two grids, two sets of coarser centres under the same byte lose the key. So the signer stores its set and its kind of test with the key, takes neither from a request, and derives the secret behind its nonces from the byte and the set. Without this derived secret it also loses the key when a stock signer that is handed $`\mu`$ serves the same key.<sup>[measured](../../code/calc/variants/more_room_inputs.py)</sup>
- A key is no stronger than the widest format that anyone accepts for it, and its formats all spend from one common budget of leaks.
- The strong form is between 8 and 9 bits weaker at steps 3b and 5 (Table 1). Several of our proofs embed one instance in many keys, and in its present form that step does not transfer to steps 3a, 3b and 5.
- Looser tests are not quite free. A forger may wager on an attempt the group never released. The more often a test accepts, the larger the loss this wager inflicts on the proof, with a maximum of 4.0 bits on SelfTargetMSIS.<sup>[computed](../../code/calc/variants/more_room_coarse.py)</sup> Under the specification's formula, that is about the margin SelfTargetMSIS holds over MLWE. For quantum attackers of bounded depth, SelfTargetMSIS can come out the cheaper of the two, and in that case the loss counts in full. [Rime's proof](../../proofs/rime.md) also pays for the error of its sampler, in proportion to the number of attempts. At $`2^{64}`$ sessions this costs half a bit for 17 of 17 at step 1 and about 10 bits for 25 of 25 with hints of three bits, so parameter sets with thousands of attempts need a finer sampler.<sup>[computed](../../code/calc/variants/more_room_coarse.py)</sup>
- Checks on responses must be adapted. Nilas identifies cheaters with a norm test, which works well with a limit on the number of hints. If the only remaining constraint is a bound on individual coefficients, cheaters can concentrate their norm in spikes that pass this test, and spikes at the same positions sum to more than the bound. Nilas then cannot use all of the new room on this test and still identify cheaters. A separate norm on each polynomial regains only some of that room: at step 1 with $`T = 17`$ a key lasts 13,100 signatures, up from 8,220, compared with 85,900 when no one is identified.<sup>[computed](../../code/calc/variants/more_room_capped.py)</sup> Whether it avoids false accusations has not been settled.
- Not all of the reserve is slack. The designers put to one side attacks tailored to the infinity norm, pointing to a preliminary analysis and to the approximations made in the adversary's favour, which, as we read them, include the reserve. Step 1, moreover, spends the few bits of the strong form that the specification makes no claim for.

## Related work

Earlier work already uses hints that take several values. [*Dilithium-G*](../../references.md#dilithium-g), a Gaussian signer on the same ring, allows them to be "larger integers". [*Raccoon*](../../references.md#raccoon) sends $`\mathbf{w}`$ minus the rounded value and checks its norms. [*HAETAE*](../../references.md#haetae) encodes such a hint close to its entropy (sections 3.5 and 4.2). The two-party [*TOPCOAT*](https://link.springer.com/article/10.1007/s10791-024-09449-2) needs fewer than three additional bits per coefficient for carries.

[Berman, Doubchak and Livne, 2024](https://eprint.iacr.org/2024/1660) refine the signer's test on $`c\mathbf{t}_0`$. Their evaluation of the test drops more low bits of the key and places no limit on hints. In section 3 they note that these two changes slightly harm security and that the specification's estimate gives the limit no credit.

[*Mithril*](https://eprint.iacr.org/2026/013) (section 3) observes that hints constrain the second response much more than the first, and widens only the first. [*Finally!*](https://eprint.iacr.org/2025/872) performs rejection locally, under a verifier it defines itself and with rounded keys and commitments, for groups of up to eight signers; its signature is 2.7 kB, at a lower security level. [Damgård et al., 2021](https://eprint.iacr.org/2020/1110) let bounds grow with the number of signers. Wider moduli are treated in [What a changed verifier buys](../published/published-own-verifier.md).

## Files

- [The lower bound for local tests](local-nonces.md) and [the open commitment](../test-hidden/open-commitment.md).
- [The format script](../../code/calc/variants/more_room_format.py), which produces Figure 1 and the sizes under an ideal code.
- [The local-test script](../../code/calc/variants/more_room_local.py), which produces Table 1.
