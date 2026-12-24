# Moulin in two rounds

In a variant of [majority Moulin](moulin-majority.md), set out on this page, a large group with an honest majority signs in two rounds after the message. When signers hash in the clear, without a binding factor like FROST's, and exchange messages through an untrusted coordinator that chooses the request, [the bound on rounds](../walls/rounds.md) allows no fewer than two. If the coordinator and even one signer not co-located with it are corrupt and choose the request, one round is impossible, with or without an honest majority. Instead, the honest majority makes two rounds affordable.

In majority Moulin, $`T`$ of $`N`$ parties jointly compute a standard ML-DSA signature, one accepted by the FIPS 204 verifier as written. Of these parties, $`f`$ or fewer are corrupt, with $`f \lt T/2`$, and all traffic runs through a coordinator that is not trusted. At the end of each attempt comes a rejection test on a single number. The signers open that number only under a uniform mask. We write $`v`$ for the opened, masked number and $`b`$ for the verdict, 1 for a passing attempt and 0 for a failing one.

In majority Moulin, three dependencies account for the rounds after the message. The challenge depends on the commitment $`\mathbf{w}`$, and the response $`\mathbf{z}`$ on the verdict on $`v`$. Four of every ten attempts fail, which makes each attempt depend on how the previous one ended. The present design breaks each of the three:

1. The commitment is opened before the message. A random coin opened in round 1 shifts it, so that challenges cannot be searched for in advance.
2. In round 2 the signers send $`v`$ and an encryption of the response. Precomputed garbled tables release the key to that encryption only if $`v`$ passes.
3. Several attempts share that round, each encrypted so as to open only after the previous attempt has failed.

The setting matches that of majority Moulin: $`N`$ up to 128, static corruption, and one standard signature under one long-term key. A cheater makes the attempt abort, and the abort does not identify anyone.

## Public commitment with a random shift

In the proof of majority Moulin, the hash $`H`$ is programmed at the point $`(\mu, \mathbf{w}_1)`$, with $`\mu`$ the message and $`\mathbf{w}_1`$ the high bits of the commitment. Before $`\mu`$ is fixed, this point must not be predictable. The commitment itself need not be secret, for the nonce masks both parts of the key.

That is why preprocessing opens the commitment $`\mathbf{w}`$. A shared coin $`\kappa`$, opened in round 1, makes the point fresh. The coin selects a public vector $`\mathbf{y}^+`$ with coefficients in $`[-4,4]`$ to be added to the nonce. After that, the challenge is computed on $`\mathbf{w} + \mathbf{A}\mathbf{y}^+`$, and the high bits of this sum cannot be predicted before the coin opens. This shift of an already public $`\mathbf{w}`$ is the re-randomized presignature of threshold Schnorr ([Shoup, 2023](https://eprint.iacr.org/2023/1019), §1.1 and §2.4), with a short vector standing in for the scalar.

The coin is opened as a sum of what the signers contribute, and two safeguards protect it. First, it cannot open before the message is agreed. Each signer adds masks from its pairwise keys, keyed on the hash of the request, and the masks cancel only if the honest signers all hold the same message. Second, a cheater cannot shift it. A shift would be possible if only the sum were opened, so every coefficient of the polynomial of degree $`f`$ that shares the coin is opened instead, and each signer checks that the reply has exactly $`f+1`$ coefficients and that this polynomial passes through its point. The honest signers, at least $`f+1`$ of them, hold points that determine the polynomial.

## Sending the response with the test value

Majority Moulin builds the tested number $`\theta + E`$ from the challenge and from its shared values, and an attempt passes if this number lies in a window. The signers open it masked, as $`v = \theta + E + r`$ with a uniform mask $`r`$. The batch (the shared material that majority Moulin precomputes) contains shared bits that record which of 120 cells $`r`$ lies in.

In majority Moulin the signers send $`\mathbf{z}`$ last, after they have seen $`v`$ and opened the verdict $`b`$. In this section's protocol, $`\mathbf{z}`$ must go out along with the shares of $`v`$, before anybody has seen $`v`$.

The signers instead prepare the verdict for all cases, and a coarse value of $`v`$ is sufficient for that. The range of $`v`$ is split into numbered intervals, and $`d`$ is the index of the interval in which $`v`$ falls. Each interval $`d`$ has a shared bit $`b_d`$ that records whether the test passes for all values in the interval and all masks in the cell of $`r`$. Being sums of the shared cell bits, the $`b_d`$ are all formed in advance. For the true $`d`$, the verdict is $`b = b_d`$. The other bits must be kept hidden: together they narrow the position of $`r`$ to a few cells.

Garbled tables make it possible to select $`b_d`$ for the true $`d`$ with no extra round and with the other bits kept secret. For a value $`x`$ modulo 3, a party $`g`$ chooses at random a long secret key $`\Delta_g`$ and a one-time string $`K_g`$ (both vectors modulo 3) and sets the label of $`x`$ to $`K_g + x\Delta_g`$. The party publishes three rows, encrypting row $`x`$ under a hash of the label of $`x`$. Holding $`x`$ and its label at a later point lets a party open row $`x`$. Since the other two labels differ from it by a multiple of the secret $`\Delta_g`$, their rows stay closed, and a wrong $`x`$ opens nothing. A row may contain the label of another value, allowing tables to be chained and evaluated in sequence. In this case the evaluation runs from the label of $`v`$ to a key for the interval $`d`$ that contains $`v`$.

Of the parties, $`f+1`$ act as garblers. At most $`f`$ parties are corrupt, and this ensures that at least one garbler is honest. Garbler $`g`$ makes a set of tables under its key $`\Delta_g`$, and the coordinator evaluates all these sets. Garblers redraw $`\Delta_g`$ with each batch and the strings $`K_g`$ with each attempt. If one string $`K_g`$ serves two attempts under one $`\Delta_g`$, in one batch or in two whose draws repeat, the two opened labels differ by a known multiple of $`\Delta_g`$, from which $`\Delta_g`$ can be computed, and the signing key follows from one honest garbler's $`\Delta_g`$.

The coordinator obtains the label of $`v`$, a value nobody knows in advance, in the following way. The garbler secret-shares $`\Delta_g`$ among the signers, who hold shares of $`v`$ already. The products of the shares of $`\Delta_g`$ and of $`v`$ lie on a polynomial of degree $`2f \lt T`$, and that polynomial is determined by the $`T`$ signers. Each signer multiplies its two shares, scales the result by its Lagrange coefficient and sends it under a mask that cancels out in the sum. To its term the garbler adds $`K_g`$. The terms sum to the label $`K_g + v\Delta_g`$. Getting labels from local products in this manner adds no round, and the shares of $`\Delta_g`$ need not be checked for consistency.

## Digits over small primes

A table with a row for each value of $`v`$ would be far too long, so there is one short table to each digit of $`v`$. The values in majority Moulin are shared modulo a 44-bit prime $`P`$, and the digits of $`v`$ modulo $`P`$ are not linear functions of the shares. We move $`v`$ instead to the integers modulo a product $`M`$ of small primes. Residues modulo these primes are linear. Addition of garbled labels on them is free, and the labels convert to mixed-radix digits ([Ball, Malkin and Rosulek, 2016](https://eprint.iacr.org/2016/969), §6). In this representation the label of $`v`$ has as many parts as there are primes.

When $`M = 3\cdot5\cdot7`$, the mixed-radix digits of $`v`$ satisfy $`v = d_1 + 3d_2 + 15d_3`$. The lowest digit is $`v \bmod 3`$. In its row are the values to be subtracted from the labels modulo 5 and 7. A division by 3 follows, after which the labels are those of $`(v - d_1)/3`$, whose residue modulo 5 is $`d_2`$. The same continues up to the top digit, which is the interval index $`d`$ from the previous section. Because $`v`$ is public in this design, a digit needs only one table, and that table has as many rows as its prime.

The conversion to small primes happens in advance, before the challenge $`c`$ is known, and $`v`$ cannot be converted at that stage. However, $`v`$ is a sum of shared values weighted by $`c`$, and the values that $`c`$ will weight are converted in place of $`v`$. These are 256 coefficients of the nonce times the key, 127 of the key times itself, and the sum $`E + r`$ with the constant term of that product, whose weight is fixed. Each garbler converts its additive shares of these 384 values by scaling them by $`M/P`$ and applying unbiased randomized rounding. The rounding is accounted for by widening each interval by a small margin.

In the conversion a corrupt garbler could introduce a large error, which would move the window of the test and undo the rejection. Being linear modulo both $`P`$ and $`M`$, the error is bounded by random subset sums, which are opened under masks in both rings. In the packed case at 17 of 25, with $`M`$ close to $`2^{38}`$, any error the bound admits shifts the window by less than 0.01 on the scale of $`\theta`$ ([script](../../code/calc/moulin/majority-two-rounds.py)), and honest rounding alters the acceptance probability by less than $`2^{-45}`$ ([Lemma 2 of the proof](../../proofs/moulin-two-rounds.md#2-the-theorem)), a change covered by the slack that majority Moulin's rejection theorem allows.

The digits are inexpensive because of the ring modulo $`M`$. Without that ring, one could aim for two rounds by way of [a test in product form](../../proofs/product-form-test.md#4-what-the-test-costs). For an exact Gaussian nonce at the widths for up to 40 signers, that test accepts 0.25 of attempts at a cut of $`2^{-130}`$ and 0.31 at $`2^{-70}`$, which is about half of what the scalar test accepts.<sup>[computed](../../code/calc/obstacles/product_form.py)</sup>

## Output seeds

The last rows of the evaluation must depend on the bits $`b_d`$, which no garbler knows. Each garbler $`g`$ draws a reject seed $`\sigma_g^0`$ for each attempt and a second key $`\Delta'_g`$ for each batch, and it shares this key among the signers at degree $`f`$. A reject seed that serves two attempts reveals $`\Delta'_g`$ and with it the signing key. Its accept seed is $`\sigma_g^1 = \sigma_g^0 + \Delta'_g`$. It sends its share of $`\mathbf{z}`$ encrypted under the accept seed. The reject seed opens the next attempt, as the next section describes.

Output row $`d`$ holds $`\sigma_g^0 + b_d\Delta'_g`$ for each garbler. This equals the accept seed when $`b_d = 1`$ and the reject seed when $`b_d = 0`$. It is also a sum of local products, because the signers hold shares of both $`b_d`$ and $`\Delta'_g`$. The message plays no part in it, and it is precomputed.

Each garbler masks every output row, using for row $`d`$ the key that its tables give for interval $`d`$. The true row is the only one that even a corrupt garbler can read. That row holds either the accept seeds of all garblers or the reject seeds of all of them.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/two-rounds-walk-dark.svg">
  <img src="../../figures/two-rounds-walk.svg" width="640" alt="The opened value arrives with a label. Tables are walked along its digits, one row each. The last key uncovers one output row, which gives the seed that opens the response or the seed that opens the next attempt.">
</picture>

**Figure 1.** Evaluation of $`v = 40 = 1 + 3 \cdot 3 + 15 \cdot 2`$ modulo $`M = 3 \cdot 5 \cdot 7`$ through the tables of one garbler. Rows are numbered from 0, starting at the top. The last key opens one of the output rows. That row contains the accept seed if $`b = 1`$ and the reject seed if $`b = 0`$. The accept seed opens the response, and the reject seed opens the next attempt. For 17 of 25 under majority Moulin's packing, the real $`M`$ has [ten prime factors and 38 bits](../../code/calc/moulin/majority-two-rounds.py), and an output row opens only when the keys of all garblers select it.

## Chaining attempts

Since four attempts in ten fail, two rounds per attempt would still add up to well over two rounds per signature. The attempts are chained to avoid that. The request lists five attempts. Each garbler encrypts its message for an attempt under its reject seeds from all earlier attempts. The coordinator opens the messages in order and stops at the first pass. The messages after the pass can never be opened, because the reject seeds of the passing attempt are never revealed.

Later requests can use the unopened attempts. Each garbler remembers every attempt that it has listed. Shown its own accept seed $`\sigma^1_g`$, a garbler learns which attempt passed and erases its records of the attempts that follow it. It does so once for a list, and frees an attempt in no other way. A new coin gives those attempts new challenges, so a signature uses no more nonces than in majority Moulin.

## Protocol

The message has not yet arrived when the signers build majority Moulin's batch, convert the 384 values to small primes, run the subset-sum check and open $`\mathbf{w}`$. After it is built, a batch is put through the later steps one time only. If they fail, time out or are abandoned, the batch is discarded: a second run would reuse the check's masks, and with two checks, sums and differences of the converted values would become visible. The garblers share their keys and garble their tables. Local products form the output rows, each garbler masking its own.

Round 1 has each signer approve $`\mu`$ for this committee and send masked shares of the coin's polynomial. Each garbler tests that the coin is unused and that the listed attempts are distinct and unused, and it marks them as it sends.

In round 2, each signer checks its point on the coin's polynomial, computes the challenge $`c`$, and sends masked shares of $`v`$ and of the label of $`v`$ for every garbler. Each garbler adds its share of $`\mathbf{z}`$ under its accept seed and encrypts its message for each listed attempt. It never answers the same coin twice.

Last, the coordinator evaluates the tables, reads the seeds, and either opens the next attempt or assembles the signature. The tests of every step are in [the protocol](../../proofs/moulin-two-rounds.md#1-the-protocol).

## Security

The argument runs like majority Moulin's, with the hash programmed. [The theorem](../../proofs/moulin-two-rounds.md#2-the-theorem) is over majority Moulin's ideal batch, for classical queries and up to $`2^{60}`$ prepared attempts, and it covers no phase of six rounds. Its first two steps are sketches. So is the join with the key files, which the same key signs in six rounds.

The simulator derives $`\mathbf{w}`$ from the challenge and the response, but here $`\mathbf{w}`$ has to be revealed before the message. The coin enables this. It opens with the last honest message of round 1; at that moment the proof assigns fresh values to the random oracles. These values do not depend on the past, which permits the simulator to draw the shift $`\mathbf{y}^+`$, the challenge, $`v`$, $`b`$ and $`\mathbf{z}`$ ahead of time, when $`\mathbf{w}`$ opens. An attempt can be listed repeatedly, and the simulator applies its draws at the listing that no pass precedes. No two lists share a coin, so the simulation holds however many sessions run concurrently, and it never rewinds.

At each table, evaluation touches one label, and the remaining labels lie off the evaluation path. Round 2 releases only $`v`$, the verdict $`b`$ and, for a passing attempt, $`\mathbf{z}`$, until a hash query hits one of those other labels, and such a hit requires guessing 200 bits. Majority Moulin's ideal signer releases the same, only here on a shifted nonce, and the rejection theorem accordingly does away with the dependence on the key.

Either a forgery is then a key-only forgery of ML-DSA-65 with $`\mathbf{t}`$ public, which [a lemma on <b>t</b><sub>0</sub>](../../proofs/low-bits.md) ties to the standards themselves, or, after MLWE has made $`\mathbf{t}`$ uniform, it solves SelfTargetMSIS, one of ML-DSA-65's own lattice problems. The machinery of the protocol brings in two more assumptions, SHA-3 as a random oracle and ML-KEM.

## With helpers

In [helped Moulin](moulin-helped.md), preparation involves $`2T-1`$ or more parties, of which $`T`$ sign and $`f = T-1`$ are corrupt. Parties outside the signing set are the helpers, and they may depart before the message.

Multiplication is beyond the signers once the challenge is out, and local products are therefore no source of labels. The 384 values converted to small primes, however, are each a shared mask plus a public part, which allows the products of each garbler's key $`\Delta_g`$ with these masks to be formed in advance. The helpers deliver these products as pseudorandom shares with one public correction; the signers all garble, and a one-time MAC secures the round-1 coin. This form is a sketch.

Packing reduces the hand-off. It is light when helpers are many and signers few, and heaviest when nothing packs.

## Limits

- A nonce may face at most one challenge. No list may name an attempt twice or be cleared twice, and no garbler may answer a coin twice. Any breach of these rules makes one nonce meet two challenges through a list, and the coordinator then recovers the key unaided.
- Majority Moulin tolerates a cloned or reset party by means of its sealed layer. Here that layer is no help, and its claim lapses. The key is lost to one cloned or reset garbler acting with $`f`$ corrupt parties, garblers or not, while a FROST signer loses its share only [one use later](../across/state.md). A batch that additionally feeds majority Moulin's own six-round signing under separate records is equally fatal to the key. Lacking that layer, a single party whose random draw for a batch repeats under the same shares surrenders the key to $`f`$ corrupt signers.
- $`\mathbf{w}`$ being public, the coin carries all of the security. An attacker who knows the coin can mount a birthday search costing $`2^{115}`$ calls.<sup>[estimated](../../code/calc/variants/two_rounds_coin.py)</sup> Knowing the coins of three sessions, it can [search for sums of challenges](../../proofs/lower-bounds/open-sessions.md) across the three such that $`c_1 + c_2 - c_3`$ is the challenge of a forgery.
- Labels ought to be 256 bits long. A label of 200 bits is no easier to find than an AES-192 key, and NIST draws the line for the category of ML-DSA-65 there. Against deep quantum circuits it comes in below [our estimate for a standard key](../../security/margins.md). This gap closes with labels of 256 bits and longer seeds and coins, which an implementation should use.
- The limits of majority Moulin hold here unchanged. Any $`f+1`$ stored shares are enough to reconstruct the key, and signing needs only $`T-f`$ honest approvals. A batch is dedicated to one signer set, and every member of that set must respond. The batch and the records are gone once the process stops.
- One garbler holding a false table ruins every attempt, and no one is identified.

## Related designs

[Three-round majority Moulin](moulin-majority-three-rounds.md) operates on the same batches. It opens $`\mathbf{w}`$ first, then $`v`$, and last $`\mathbf{z}`$ under a term that vanishes on a true pass. The two-round version adds labels and rows with one entry for each garbler. By [our count](../../code/calc/moulin/majority-two-rounds.py), the traffic they add grows with $`f`$, from a modest fraction in small groups to an amount equal to the three-round traffic in large ones.

[Chained Moulin](moulin-quorum.md#chained-moulin) is one round longer. It retains the random shift, the chaining of attempts and the reuse of unspent nonces, and uses no tables. All signers mark what a list spends and check each value before letting the next one out. With these checks, one good signer (honest, and neither cloned nor reset) again protects a batch against clones.

[Frazil](frazil.md) shares the random shift, the chaining of attempts and the labels with this design. It has no use for the conversion or the subset-sum check, as each holder scales the pieces it holds to the small primes. In groups of up to 25 holders, Frazil's seeds for all sets of $`f`$ trade most of the bytes for computation, and in that range it pushes these ideas further. [Frazil for large groups](../across/large-groups.md), which uses pair keys, lacks a two-round form.

[Unaided Moulin in two rounds](moulin-unaided-two-rounds.md) is a sketch that generates the products behind the labels with ring-LWE, for a setting in which all signers but one are corrupt and there are no helpers. [Graupel in two rounds](graupel-lock.md) puts such tables to work on a value computed under encryption. [Pingo in two rounds](pingo-two-rounds.md), another sketch, reaches two rounds from its signers' local nonces, assuming MLWE at other distributions or sizes. Garbling the end of the hash as well brings the same tools down to [one round](garbled-hash.md).

Other designs:

- Mithril ([Celi et al., 2026](https://eprint.iacr.org/2026/013)) and our [Rime](../test-split/rime.md) finish a run in two rounds after the message when spare commitments are ready, for up to six and five parties respectively (four on average for Mithril).
- Beskar ([Kolby, Orlandi and Pawlak, 2026](https://eprint.iacr.org/2026/3023)) needs three rounds for one attempt when a majority is honest, and it also sends $`\mathbf{z}`$ under keys that open on a pass.
- Quorus 2.0 ([Bienstock et al., 2026](https://eprint.iacr.org/2026/3044)) uses four rounds, a count we read as applying to one attempt. Its signatures have the standard distribution, unlike those of this design.
- TALUS ([Kao and Chang, 2026](https://arxiv.org/abs/2603.22109)) works in two rounds and puts a cap on the number of times the key can be used.

## Credits

- The random shift of the commitment is the re-randomized presignature of threshold Schnorr ([Shoup, 2023](https://eprint.iacr.org/2023/1019), §1.1 and §2.4).
- Garbled labels on residues that add at no cost and convert to mixed-radix digits were introduced by [Ball, Malkin and Rosulek, 2016](https://eprint.iacr.org/2016/969) (§6).
- Labels for each party from local products were proposed by [Ben-Efraim, 2017](https://eprint.iacr.org/2017/1186) (Appendix B, after Ben-Efraim and Omri, against passive parties).
- The subset sums across two moduli that underpin the consistency check are due to [Rotaru et al., 2022](https://eprint.iacr.org/2019/1300) (§4).
