# Lower bounds on the bytes a threshold ML-DSA signer sends

The lower bounds on this page concern the bytes that an honest signer in threshold ML-DSA must send when all the other signers may be corrupt. In FROST a signer answers the challenge with one scalar. In each of our threshold ML-DSA designs that stay secure with all parties but one corrupt, any [helpers](../../terms.md#helper) included, a signer sends kilobytes or more. Part of that amount is forced. Under each of the three most common kinds of security proof the corrupt parties must receive a kilobyte or more, which the signer sends when no one else does. The results are about proofs and break no scheme. Each holds only under hypotheses that a design can drop, and the page names them. [The overview](walls.md) has the other lower bounds.

## The counting argument

Start from the case where only one signer is honest and the rest are corrupt. From what they hold and from what the honest signer sends, the corrupt parties compute the response $`\mathbf{z}`$. If the honest signer sends $`\ell`$ bits, the corrupt parties can list approximately $`2^\ell`$ possible responses before it speaks. Wrapping lets FROST hide the key in a list of $`2^{256}`$ points. An ML-DSA-65 response cannot wrap. Its 1,280 coefficients are short, and the next section shows that each one needs a range of about 12.6 bits.

## Exact key-free simulation

A proof is *key-free* if it simulates the honest signer without that signer's key. Such a proof forces an accepted response to have the same distribution for every key. Fix one coefficient, with challenge $`c = 1`$ and key coefficient $`s`$ in $`[-4, 4]`$. Whenever $`z`$ is accepted with some weight, the nine nonces $`z - s`$, which correspond to the nine values of the key, must each carry that weight before the test.

The pass rate $`p`$ is the share of attempts that pass the test. An attempt is one nonce used with one challenge. With two bits, a message reaches 4 points, which at best are adjacent. The key's range adds 8 to their width. The nonces behind them cover $`4 + 8 = 12`$ points, and at most a third of the attempts pass (Figure 1). A message of four bits reaches 16 points, the nonces behind them cover 24, and two thirds of the attempts pass.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/signer-bytes-room-dark.svg">
  <img src="../../figures/signer-bytes-room.svg" width="640" alt="One coefficient of the response on a line. A short message reaches four points, and the nonces that lead to them under all keys cover twelve, so at most a third of attempts pass. A longer message reaches sixteen points, the nonces cover twenty-four, and two thirds pass.">
</picture>

**Figure 1.** One coefficient for $`c = 1`$ and key in $`[-4, 4]`$. The nonces behind the responses a message reaches must cover those responses after widening by the key's range.

All 1,280 coefficients must pass in the same attempt. The number of responses that the message can reach is $`\Omega`$, about $`2^\ell`$. By the Brunn-Minkowski inequality, these shifts enlarge a set of given size least when the set has their shape, which here is a box. The best case gives each coefficient $`\Omega^{1/1280}`$ points, each widened by 8, and the pass rate satisfies

```math
\frac{1}{p} \ge \Big(1 + \frac{8}{\Omega^{1/1280}}\Big)^{1280}.
```

For $`p = 0.2`$, each coefficient needs about 6,400 points (12.6 bits), making the message sent after the challenge at least 2,021 B long<sup>[Lean](../../lean/LowerBounds/Bytes/Exact/Statement.lean#L82 "LowerBounds.Bytes.Exact.Mldsa65")</sup>. For the challenge 1, rejection on a box reaches this length at a pass rate above 0.199.<sup>[Lean](../../lean/LowerBounds/Bytes/Exact/Witness/Box.lean "LowerBounds.Bytes.Exact.Witness.mldsa_met")</sup> For challenges of weight 49, the exact test known to us is the test that the standard itself applies to $`\mathbf{z}`$, which needs 3,200 B. Consequently the bound is not known to be tight for these challenges, nor is the bound of the next section. The bound here has the same form as Theorem 3.1 of [Devevey, Fawzi, Passelègue and Stehlé, 2022](https://eprint.iacr.org/2022/1249), which bounds the norm of a response.

## Simulation with statistical error

Proofs used in practice accept simulated responses that differ slightly from the real ones, and under that allowance a weaker bound holds. When one random key is exchanged for another, the response shifts by a random step. A random walk built from such steps soon exits any small set of responses, and the few responses that a short message can reach form one such set. If the error is at most a hundredth of the pass rate, a bound on the walk's rate of escape gives 1,084 B for all key-independent nonce distributions<sup>[Lean](../../lean/LowerBounds/Bytes/Spectral/Statement.lean#L78 "LowerBounds.Bytes.Spectral.Mldsa65")</sup>.

## Black-box reductions that leave the hash unprogrammed

A [black-box reduction that leaves the hash alone](rung-one-costs.md) keeps the key, does not program the hashes the verifier computes and draws its signatures from an unmodified FIPS 204 signer. We add a condition here: after the message is fixed, it programs no other oracle. A valid signature that it made without the signer would be a strong forgery. Short of forging, the reduction can therefore show the corrupt parties [only what the unmodified signer gave it](rung-one-costs.md).

The list of signatures that the corrupt parties can reach on a fresh message is a function of what they hold and of the messages that the honest signer could send. This list is fixed before the reduction calls the signer. The nonce of that signer has 1,280 coefficients of 20 bits, so the probability that an attempt outputs a chosen signature is at most $`2^{-25600}`$. The signature that comes back must nevertheless appear in the list. Hence the list must contain nearly $`2^{25600}`$ points, and the honest signer sends at least 3,159 B after the message<sup>[proof](../../proofs/lower-bounds/signer-bytes.md#theorem-1-reductions-that-keep-the-key-and-set-no-oracle), [Lean](../../lean/LowerBounds/Reductions/Statement/Stock.lean#L139 "LowerBounds.Reductions.ShortMessages")</sup>.

If stated for every hash function, the bound cannot reach 3,200 B. At that length it fails for the standard signer, relayed to the coalition, under the zero matrix and a constant hash, for which the model's sampler returns the challenge 0.<sup>[Lean](../../lean/LowerBounds/Reductions/Witness/Tight.lean "LowerBounds.Reductions.Witness.length_needed")</sup> The argument adapts the incompressibility bound of [Hubáček and Wichs, 2015](https://eprint.iacr.org/2014/669) (Theorem 4.3), putting the signer's entropy in place of the output's. Hubáček and Wichs arrive at that bound by generalizing earlier bounds for garbled circuits and functional encryption.

Since a standard signature is 3,309 bytes long, no threshold scheme proved in this way saves a signer more than 5% over a plain list of signatures. Running [the whole signer under FHE](generic.md) would approach this bound, for a named set of signers and without proofs on their answers, but the computation involved is out of reach<sup>[proof](../../proofs/generic-short-answers.md#4-lengths), [computed](../../code/calc/atlas/generic-answers.py)</sup>.

## Schemes without rejection

A signer that never rejects releases every response and accepts leakage as the cost. Should its message after the challenge be short, the underlying nonce is narrow, and each response carries more information about the key. A proof that sums these leaks within a total leakage budget of one bit needs 2,019 B at 1,024 attempts, and half a bit per coefficient more with every doubling<sup>[computed](../../proofs/lower-bounds/signer-bytes.md#theorem-3-no-rejection), [Lean](../../lean/LowerBounds/Bytes/Leak/Statement.lean#L60 "LowerBounds.Bytes.Leak.AtMldsa") for the inequality</sup>. The growth stops at roughly $`2^{16}`$ attempts: beyond that count, nonces whose responses the standard verifier accepts leak more than one bit in total, for every message length<sup>[estimated](../../proofs/lower-bounds/signer-bytes.md#theorem-3-no-rejection)</sup>.

[Agrawal, Stehlé and Yadav, 2022](https://eprint.iacr.org/2022/634) show that this growth is sufficient. Through an attack that they call folklore (section 4.1), they also show that it is necessary: the noise scales as the square root of the number of signatures. [Nilas](../test-skipped/nilas.md) also skips the rejection test. It makes a fresh key for exactly $`T`$ signers, who each charge their responses to a leakage budget in memory, and retires the key. The bound of this section does not apply to Nilas, whose proof bounds the leakage of all responses jointly.

## Summary and hypotheses

The bounds are gathered in the table. Its second column marks where the byte count starts, either at the choice of a fresh message or at the moment the challenge becomes known.

| Setting, with $`T - 1`$ corrupt | Counted | At least |
|-|-|-|
| black-box reduction that leaves the hash alone and sets no other oracle | after a fresh message | 3,159 B |
| exact key-free simulation, $`p = 0.2`$ | after the challenge | 2,021 B |
| key-free simulation with error $`p/100`$, $`p = 0.2`$ | after the challenge | 1,084 B |
| no rejection, one bit of leak over 1,024 attempts | after the challenge | 2,019 B |

Each row is stated under the conditions below.

- Everything that reaches the corrupt parties enters the count of each row, whether it comes from honest signers, from helpers or from a trusted party. A row bounds this total in the run where it is longest, and it bounds what one signer sends only when the others send nothing and timing is fixed.
- The first row applies to classical reductions with static, active corruption. It assumes that the signer as standardised draws uniform nonces, which costs one step with SHAKE256 as the generator, and that the proof's other problems, like a PRF or encryption, are hard.
- The last three rows assume a key part that is uniform on $`[-4, 4]`$ and perfectly hidden by the data of the corrupt parties, with a nonce independent of it. They further assume that the combiner (the rule producing $`\mathbf{z}`$ from the messages) reads neither $`\mathbf{t}`$ from the public key nor the commitment $`\mathbf{w}`$. If the combiner reads a digest of them, as [pads](../across/state.md) (masks derived from keys that pairs of parties share) do, that digest counts as part of the message, and each of these rows drops by the digest's length<sup>[proof](../../proofs/lower-bounds/signer-bytes-inside.md#1-theorem-2-inside-a-chain-of-games)</sup>.
- The first three rows are machine-checked in Lean. The fourth is obtained by computation from an inequality whose proof Lean checks. The standard signer passes at a rate of 0.195, and at $`p = 1/6`$ the second and third rows are 1,996 B and 1,073 B.

The hypotheses of the third row hold for the standard's nonce with its test on $`\mathbf{z}`$. The row fails if the view reveals the key part or if nothing is simulated. In a toy instance, the inequality behind the row fails if the nonce depends on the key part.<sup>[Lean](../../lean/LowerBounds/Bytes/Spectral/Witness/Standard.lean "standard_met, hidden_needed, simulation_needed_at_size, apart_needed")</sup>

It is not shown here that a threshold design satisfies these hypotheses in its real game, in which public values fix the key. A wider form of the hypotheses holds in one game of the proofs of three designs: [Rime](../test-split/rime.md) (each signer tests its own part of the response), [unaided Moulin](../test-hidden/moulin-unaided.md) (multiplications by ring-LWE) and [Graupel](../test-hidden/graupel.md) (one encrypted seed that all parties expand under FHE). At the pass rate of each, the bound comes to 973 to 1,112 B unless their assumptions are broken.<sup>[proof](../../proofs/lower-bounds/signer-bytes-inside.md#2-three-key-free-proofs) for the fit of each game; [Lean](../../lean/LowerBounds/Bytes/Early/Main.lean "LowerBounds.Bytes.Early.Main.bound, rows") for the inequality and the figures</sup>

## Circumventing the bounds

Each route around the bounds abandons one of these hypotheses.

### More honest signers

The bound limits the total over the honest signers rather than each signer separately. When $`f`$ of the $`T`$ signers are corrupt, the bound is divided among the $`T - f`$ honest ones, and the average message can be shorter by that factor. A packed response like the one in [Frazil](../test-hidden/frazil.md) gains exactly that factor.

### Garbling the signer in advance

If the signer is garbled in advance, the bytes sent online are garbled-circuit keys. Before the message, the parties garble the map that sends $`c`$ to the response or to an abort. A garbled circuit requires a key for every piece of its input. The 225 bits of $`c`$ occupy 29 bytes. With a key for every byte, each signer sends its shares of 29 keys, 928 B, after the challenge, and fewer with larger tables, in a proof that programs the hash<sup>[sketch](../../proofs/lower-bounds/signer-bytes.md#ways-out)</sup>. Unless a dealer produces the circuits, the bytes that signers send in advance are enormous, since a circuit is good for one attempt and one signer set only.

Garbling changes when bytes are sent and need not lower their total. If the long-term data hide the key and the nonce perfectly and the combiner reads neither $`\mathbf{t}`$ nor $`\mathbf{w}`$, the bound for key-free simulation continues to hold for the sum of the bytes sent before and after the message.

### Long-term data that determine the key

With the key under homomorphic encryption, the ciphertexts determine it and hide it only computationally. Graupel, with its encrypted seed, is one such design. The bound for key-free simulation continues to apply to a proof that reaches a game in which the ciphertexts carry no key, the view is fixed before the response and the conditions above hold, if it gets there through aborts, factors, Rényi steps and reductions that run the adversary once. It holds at the pass rate these steps leave, barring a break of their assumptions. Graupel's proof belongs to this class, with a bound of 1.1 kB<sup>[proof](../../proofs/lower-bounds/signer-bytes-inside.md#2-three-key-free-proofs) for the game and the steps that lead to it, [Lean](../../lean/LowerBounds/Bytes/Early/Main.lean "LowerBounds.Bytes.Early.Main.rows") for the figure</sup>. If decryption shares were asymptotically shorter than the plaintext, they would match the form of split FHE, from which obfuscation follows when both split FHE and LWE are subexponentially secure ([Brakerski, Döttling, Garg and Malavolta, 2020](https://eprint.iacr.org/2020/394), Theorem 1.1).

### Fixing part of the response in advance

Fixing part of the response early makes the last message shorter but does not escape the bound. The shares of $`\mathbf{y}`$ and $`\mathbf{s}_1`$ are made public early, masked by vectors from a public subspace, as $`\mathbf{y} + \mathbf{B}\mathbf{k}`$ and $`\mathbf{s}_1 + \mathbf{B}\mathbf{k}'`$ for a public matrix $`\mathbf{B}`$. The last message need carry just the combined mask $`\mathbf{k} + c\mathbf{k}'`$, which is shorter. A linear map that annihilates the subspace leaks exact equations on $`\mathbf{s}_1`$, and each polynomial saved takes one off the rank of the key's MLWE instance<sup>[sketch](../../proofs/lower-bounds/signer-bytes.md#ways-out)</sup>. The saving in bytes comes out of the key's hardness.

## Consequences

In these settings, at $`p = 0.2`$, FROST's bandwidth under one key remains out of reach by at least a factor of eleven, 1,084 B against 96. Even at a pass rate of one in a million and with key coefficients on $`[-1, 1]`$, a goal other than standard ML-DSA, the factor is approximately six, at [572 B](../../proofs/lower-bounds/signer-bytes.md#theorem-2-key-free-simulation). Neither a signer co-located with the coordinator nor [ideal obfuscation](../../proofs/lower-bounds/signer-bytes.md#ways-out), whose proof answers an oracle, falls under the bounds.

At the same time, the bounds are well under the total traffic of our practical signers under one long-term key, with all but one corrupt and no outside party. This leaves unsettled, from both sides, whether [a few kilobytes under one key](../across/frontier.md) can be reached with tolerable computation.

The function-dependent preprocessing of [Wang, Ranellucci and Katz, 2017](https://eprint.iacr.org/2017/189), section 1.1, is akin to garbling the signer in advance: there the circuit is garbled jointly before the inputs are known, and the online phase merely evaluates it. The [proofs](../../proofs/lower-bounds/signer-bytes.md) cite more sources and related work, on the bounds and on ways of escaping them.

## Local tests in two rounds

[Local tests in two rounds](../../proofs/lower-bounds/local-rounds.md#1-two-rounds-carry-many-responses), where each signer tests its piece of the nonce and announces an accept bit, are bounded by a counting argument along the same lines. The argument assumes that:

- the pieces of the nonce are independent, and none of them is partly fixed by a shared string;
- the response is the sum of the pieces;
- the accept bits are independent and cannot be predicted from public values, shared strings, the key or the state of another signer.

When these hold, the one message a signer sends after the challenges must carry approximately 1.7 kB or more for each attempt that may sign. This holds unless MSIS is solved, or unless the signer learns, before sending, which attempts the others accept, as it can when co-located with the coordinator. The figure assumes the widths of [Earned responses on a menu](../test-split/rime-earned-nearer.md), a variant of Rime, with exactly 17 of the 25 signing, on ML-DSA-87's verifier<sup>[computed](../../code/calc/variants/corner_prove_local_bounds.py)</sup>. The bound is proved, and [Lean](../../lean/LowerBounds/LocalRounds/Main.lean#L7 "LowerBounds.LocalRounds.bytes") checks it for ideal draws but leaves out the reduction to MSIS and the step that places a design in this class.

## Further material

The [proofs](../../proofs/lower-bounds/signer-bytes.md) set out the models, tables for other pass rates and key widths, and [the designs that fall within each setting](../../proofs/lower-bounds/signer-bytes-inside.md). [A script](../../code/calc/bounds/signer-bytes.py) produces the figures. For [aggregates](aggregation-bounds.md), the same count gives a bound of 767 bytes per signer.
