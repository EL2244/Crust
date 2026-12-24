# Moulin's pick with a centred row: any file named before the commitment opens is safe

Described here are the pick with a centred row, which [Moulin in blocks](block-sessions.md#5-the-signing-layer) uses, and one lemma about it. By Lemma 1, Theorem A of [the signing layer](moulin-signing.md#2-the-theorem) continues to hold under this pick for any file that the adversary names before $`\mathbf{w}`$ opens. For how signers take, keep and read the file, see [Table B of the proof for blocks](block-sessions.md#5-the-signing-layer).

With a reduced basis of a public lattice, one can centre a row of $`\mathbf{w}`$. The two parts of the nonce may then be a quarter wider, and the number of attempts goes down ([fewer attempts](../ideas/test-hidden/fewer-attempts.md)). The pick obtains this row from a public file of nearest-plane tables and two short vectors. The tables and the first vector share [the format](../specs/glaze-centred.md#4-the-lattice-and-the-file) and [the maker](../specs/glaze-centred.md#6-making-testing-and-installing-the-file) with Glaze's centred row ([code](../code/glaze/centred)), and [a script](../code/calc/variants/block_attempts.py) simulates the pick on such a file. Nearest plane maps the first row of the commitment to a polynomial, and the short vectors spread that polynomial into the offsets among which the pick chooses. Anyone can make the file from public values, and no secret enters it. The task of each block carries the file's hash. Each signer tests the length and this hash on the bytes in hand at check C1, before $`\mathbf{w}`$ opens, and its batch keeps these bytes and this hash for the pick. With the row read by the tables fixed, the other five rows keep a uniform distribution. From this, the probability that a given string is a point is below $`2^{-4460}`$, and Theorem A holds with that term in place of $`2^{-5360}`$.

Lemma 1 is set in the model of Theorem A. That model has static corruption of up to $`T - 1`$ signers and the coordinator, classical queries, ideal key generation and resharing, and the parameters set in the layer's specification. Its endpoint is the core of Theorem A, with $`H`$ programmed: a key-only forgery, given $`\mathbf{t}`$, of ML-DSA-65 as standardised (rung 1), or the MLWE and SelfTargetMSIS problems behind ML-DSA-65 (rung 2). The wider nonce amounts to a change of parameters, and for blocks [Theorem A′](block-sessions.md#5-the-signing-layer) covers that change.

## The pick

**The pick with a centred row.** The file has 619,840 bytes: [Glaze's file](../specs/glaze-centred.md#4-the-lattice-and-the-file) and 768 more for $`v_1`$. It holds tables for nearest plane ([Babai, 1986](../references.md#babai86)) and two short vectors $`v_0, v_1`$, and every string of its length decodes. Nearest plane on row 0 of $`\tilde{\mathbf{w}}`$ gives a polynomial $`u`$. The offsets are $`(u + X^ev_0 + X^{e'}v_1, X^{e'}, 0, 0, 0)`$ for $`e \lt 512`$ and $`e' \lt 16`$. Pick adds $`\mathsf{rd}(u\mathbf{a}_0)`$, $`\mathsf{rd}(X^ev_0\mathbf{a}_0)`$ and $`\mathsf{rd}(X^{e'}(v_1\mathbf{a}_0 + \mathbf{a}_1))`$ to $`\tilde{\mathbf{w}}`$ modulo $`2^{14}`$, for the first two columns $`\mathbf{a}_0, \mathbf{a}_1`$ of $`\mathbf{A}`$, scores and ranks the sums as in the layer, and returns $`\bot`$ if two of the values $`\mathbf{w}_1`$ of its first 16 offsets are equal, all formed before one is hashed. Assemble adds the picked offset to the response.

Lemma 1 reads three things of this rule.

1. The file is fixed before $`\mathbf{w}`$ opens, and the pick reads that file and no other.
2. The polynomial $`u`$ is a total function of the file, $`\mathbf{A}`$ and row 0 of $`\tilde{\mathbf{w}}`$, and $`(v_0, v_1)`$ is a total function of the file. Neither draws a coin or calls a hash.
3. Equal points end the attempt before any hash.

## Why it is secure

The proof is Theorem A's proof in [the signing layer](moulin-signing.md), altered at three points: Lemma 8, Lemma 10 and Game 7 of that proof.

**Lemma 1 (any file is safe).** Theorem A of [the signing layer](moulin-signing.md) holds for the pick with a centred row, with $`2^{-4460}`$ in place of $`2^{-5360}`$, if its adversary $`\mathcal{B}`$ names the file from its view before $`\mathbf{w}`$ opens.<sup>proof</sup>

*Proof.* In its Lemma 8, fix row 0 of the honest commitment. This fixes $`u`$, and the other five rows stay uniform, so a given string is a point with chance at most $`2^{13}(2 \cdot 1024^2(512/q)^2)^{640} \lt 2^{-4460}`$. Distinct points enter only its Lemma 10. Draw the 16 streams first, and program them only if the points differ. That event reads $`\mathbf{w}`$ and the file, so both games end the attempt alike, and Game 7 needs no abort for it. No other step reads the offsets. □

Lemma 1 is proved on paper, and its form for blocks is proved in Lean. In [the Lean model of the pick](../lean/Block/Signer/Statement/Pick.lean), the file is an arbitrary string, and $`u`$, $`v_0`$ and $`v_1`$ are arbitrary functions under item 2 above. Lean proves [Theorem A′](../lean/Block/Signer/Main.lean#L7 "BlockSigner.Main.bound") at key set 4, with constants of its own, for all such rules and for all files named for a block before an attempt of that block opens. In that formal version, [the count of points](../lean/Block/Signer/Main.lean#L19 "BlockSigner.Main.points_rare") comes to $`2^{-4465}`$. The model does not include the file's format or nearest plane itself.

## Limits

- *If the file is named late, forgery follows.* Suppose a signer takes the file at the pick without testing it. The coordinator can then choose one polynomial of the offset after $`\mathbf{w}`$ opens. It then searches the approved message and a new one for two equal challenges, at around $`2^{115}`$ hash calls. The count appears in [the proof for blocks](block-sessions.md#5-the-signing-layer).<sup>[measured](../code/calc/variants/block_centred_late_file.py) with a truncated challenge; sketched at full length</sup>
- *Ranking is compulsory for the pick.* If it takes the passing challenge with the largest score and not the ranked one, the release then depends on the key. Other shortcuts in the pick leak here as they do for [unaided Moulin](../ideas/test-hidden/fewer-attempts.md).
- *The file affects the rate of attempts.* Lemma 1 covers any file named in time. For a useless file, though, the probability that an attempt at the scales $`(4, 16)`$ among 17 signers signs is 0.46,<sup>[computed](../code/calc/variants/block_attempts.py)</sup> and a file with repeating points pushes the rate down to zero. As a safeguard, a signer may test the file's rate at C1, an option in [Table B](block-sessions.md#5-the-signing-layer), and refuse the task. The test reads the file and $`\rho`$ only. It does not change the scales: the key's byte and the number of signers fix them, and the plain pick at $`(5, 20)`$ belongs to a key made at the low digit 5.
- *The reductions run nearest plane* once for each Open, so the lemma has content only where this step is cheap.

## Neighbours and credit

The centred row comes from the note [fewer-attempts.md](../ideas/test-hidden/fewer-attempts.md). Nearest plane is due to [Babai, 1986](../references.md#babai86). The same tables appear in [Glaze's centred row](glaze-centred.md), where nonces are local and the file is named before the toss. The sketch [Moulin on lines and long silent batches](../ideas/test-hidden/joined-scalar-test.md) adopts the same pick.
