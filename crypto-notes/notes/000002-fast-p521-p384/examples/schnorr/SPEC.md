# An EdDSA-style Schnorr signature on P-521

This scheme on P-521 is an example of what can be built on the [C implementation](../../code/small/C.md) of [this note](../../README.md). As the signature includes R, it can be verified in batches and with [half-size scalars](../../writeup/08-verification.md#half-size-scalars), two half-length scalars that replace the challenge, and it is the workload for these methods ([chapter 8](../../writeup/08-verification.md#signatures-that-include-r)). It is not a standard; use ECDSA where other software has to verify the signatures.

Two bounds in the classical random-oracle model are proved in Lean for the scheme defined below ([Security](#security)). These proofs do not model running time. The first is a concrete bound that reduces strong unforgeability in the multi-user setting to discrete logarithms. It provides security only under an assumption about algorithms as costly as the reduction, and that reduction computes a discrete logarithm by rewinding a forger. Rewinding loses a factor $q$, the forger's number of steps (its queries and its output), and a square root, so for forgers that use $2^{100}$ steps and as many group operations the bound guarantees no better than about $2^{-110}$. The second bound is on batches. With 32 uniform bytes drawn after the list of signatures is fixed, a forger that takes at most $q$ steps has probability at most $2^{-127}+q/2^{256}$ of getting a batch that contains an invalid signature accepted.

## Definition

G generates the group of curve points, whose order n is prime. L is 66. be(x) encodes x as L big-endian bytes, be8(x) as eight, and int converts big-endian bytes to an integer. The operator || concatenates strings, and e[i..j] selects bytes i to j - 1. The byte 1b is 27 written in hexadecimal and equals the length of the label. The label begins with FASTP, the prefix of the names in the C implementation. The message is M and ctx is a context string. The random string of a batch, rnd, is defined after the block.

    label     = "FASTP-SCHNORR-P521-SHAKE256" (27 bytes)
    enc(Q)    = the compressed SEC 1 form, L + 1 bytes long, of a point other than infinity; dec inverts enc or fails
    H(role, ctx, data, m) = the first m bytes of SHAKE256(1b || label || role || len(ctx) || ctx || data)
                            (1b, role and len(ctx) are single bytes; ctx has at most 255 bytes)
    scalar(h) = int(h) mod n, for L + 32 bytes h;   nz(x) = 1 if x = 0, x otherwise

    key from an L-byte seed   e = H(0, "", seed, 2L + 32),  a = nz(scalar(e[0..L+32])),  prefix = e[L+32..2L+32],  pk = enc([a]G)
    signature of M            r = nz(scalar(H(1, ctx, prefix || pk || M, L + 32))),  R = enc([r]G)
                              c = scalar(H(2, ctx, R || pk || M, L + 32)),  s = (r + c a) mod n,  sig = R || be(s)
    verification              s = int(sig[L+1..2L+1]) < n,  A = dec(pk) and R = dec(sig[0..L+1]) succeed,  c as in signing,  [s]G = R + [c]A
    batch of m signatures     t = H(3, "", rnd || be8(m) || pk_0 || sig_0 || be(c_0) || ... , 16 m),  z_i = int(t[16 i..16 i + 16]) | 1
                              w_i = z_i 2^(130 (i mod 4)) mod n
                              all s_i < n, all dec succeed,  [sum w_i s_i]G = sum [w_i]R_i + sum [w_i c_i]A_i

rnd is a string of 32 fresh random bytes, unknown to the parties that produced the signatures. The factors 2^130, 2^260 and 2^390 assign neighbouring signatures to different parts of the scalar's length, so that four tables of signed sums of points R share one row of full length (the second form in [chapter 8](../../writeup/08-verification.md#batch-verification)). [schnorr.h](schnorr.h) derives other weights from the same t ([below](#the-batch-verifier-in-c)).

Signing reads the message, the context and the public key twice, and none of them may change between the two reads. Two signatures that share r but differ in c reveal the key.

## Security

Both bounds below are stated in the classical random-oracle model. A forger makes its queries in sequence and finishes by outputting its forgery; $q$ is the number of these steps, including the final one.

### Single signatures

The forger gets the public keys of arbitrarily many uncorrupted users and may request at most $`q_s`$ signatures from them. It wins by outputting a context, a message and a string that verification accepts under some user's key, provided that no signer holding that key returned that string for that context and message. These conditions define strong unforgeability in the multi-user setting.

Assume first that keys and fresh nonces are uniform scalars. Rewinding a forger that wins with probability $\varepsilon$ recovers a discrete logarithm with probability $\eta$, where

$`\displaystyle \varepsilon\le \frac{q_sq}{n}+q\Big(\frac1n+\gamma\Big)+\sqrt{q\eta} .`$

The quantity $\gamma$ bounds how far the probability of a particular challenge exceeds $1/n$. It is $2^{-784}$ ([Lean](../../proofs/NistP/Protocol/SchnorrSecurity.lean), `reduction`).

For the scheme on byte strings, where the keys and nonces of $\nu$ users come from uniform seeds of $L$ bytes, the bound increases by $`(\nu+q)(2^{-256}+1/n)+2\nu(\nu+q)/256^L`$ ([Lean](../../proofs/NistP/Protocol/SchnorrSeeds.lean), `reduction_bytes`). For $2^{32}$ users, $2^{64}$ signatures and $2^{100}$ steps, the terms besides the root sum to less than $2^{-155}$.

The root sets the size of the bound. Since baby-step giant-step finds a discrete logarithm with probability of the order of $t^2/n$ in $t$ group operations, an assumption about algorithms of that cost cannot put $\eta$ lower; at $\eta=t^2/n$ the root is $t\sqrt{q/n}$. For $t=q=2^{100}$ it is roughly $2^{-110}$, and it reaches 1 at about $t=q=2^{174}$ (`reduction_root`). These figures measure the loss in the reduction: a forger that spends the $2^{100}$ operations on the logarithm of a key wins with probability of the order of $2^{-321}$.

The bound translates into security only under an assumption about algorithms with the cost of the reduction, since running time is not modelled. The reduction in `reduction_bytes` draws $\nu$ scalars and two tapes of $q$ cells, and it takes each hash value from its tapes when that value is first asked for. For a forger that halts within $q$ steps, it runs the forger twice, including everything the forger computes or has precomputed. Each run adds one scalar multiplication per key, two per signature and two for the forgery, and a few lookups per step among the values already stored. The Lean definitions search lists; the count assumes a search tree, which avoids $q^2$ comparisons.

The oracle is a finite table, defined on messages no longer than some fixed maximum, and that maximum does not enter the bound. It represents SHAKE256 outputs of no more than $2L+32$ bytes. The longer outputs, which only the batch verifier reads, are out of the forger's reach.

Further theorems state the rules of the game and the bound $2^{-155}$ on the terms other than the root, and they give explicit forgers against the variant whose challenge omits the message and, for two keys at a known difference, against the variant whose challenge omits the key ([Lean](../../proofs/NistP/Protocol/SchnorrRules.lean)). The second forger shows what hashing the key prevents when keys are related, but it does not show whether the bound needs the key to be hashed. The game draws its keys independently, so this forger wins it only if the difference happens to be the assumed one or the challenge is zero (`forged_without_key_iff`).

Machine-checked proofs of forking lemmas and of the unforgeability of Schnorr signatures exist in EasyCrypt ([2025/573](https://eprint.iacr.org/2025/573)) and in Lean (VCVio, [2024/1819](https://eprint.iacr.org/2024/1819), [2026/899](https://eprint.iacr.org/2026/899)).

### Batches

The forger outputs a list of signatures with at least one invalid entry. Then rnd is drawn. The probability that the batch is accepted is at most $2^{-127}+q/2^{256}$ ([Lean](../../proofs/NistP/Protocol/SchnorrBatchOracle.lean), `verifyBatch_oracle`). The second term covers the event that the forger asked for a hash value with this rnd. Otherwise the weights are uniform. Once the other weights are fixed, the weight of an invalid signature can take $2^{127}$ values, all distinct mod $n$, of which at most one satisfies the equation. Here the hash is modelled as random only in role 3, so the forger may know the private keys.

A verifier whose weights are fixed beforehand, whatever the list, accepts some pair of invalid signatures (`known_weights_pass`). The scheme hashes the list into the weights, so a forger that knows rnd still has to try lists, and the bound then becomes $q\,2^{-127}$ (`verifyBatch_known`).

### The batch verifier in C

[schnorr.h](schnorr.h) verifies lists of fewer than three signatures one by one. For longer lists it computes t as defined and passes the 16-byte pieces of t to [`fastp_check_claims`](../../code/small/C.md#further-calls), which computes its own weights as $w_i=2^l-1-2t_i$ for $t_i$ = int(t[16 i..16 i + 16]), with $l=176$. It checks one equation per group of up to 83 signatures, filled up with fixed true *claims* [s]G = R + [c]A on public points. If one of its additions meets an exceptional case, it checks the signatures of the group one by one.

Both verifiers accept every list of valid signatures, and they can differ only on lists that contain an invalid signature. The theorems above concern the weights of the definition. It is argued as follows that their bounds also hold for the verifier in C. A list passes only if the group with the invalid signature passes. Weights from two different pieces differ by less than $2^{129}<n$, so the map from pieces to weights is injective modulo $n$, and for uniform pieces the equation of that group holds with probability at most $2^{-128}$ ([Lean](../../proofs/NistP/Small/Extra/Batch.lean), `weightAt_sound`). The steps from the hash to uniform pieces do not depend on the map.
