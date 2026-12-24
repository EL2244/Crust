# Nilas with column-shared keys

The variant of [Nilas](nilas.md) on this page is meant for groups that have honest signers to spare. Each signer holds one short polynomial of the key, its *column*, and sends one polynomial of the response, down from five. Pairwise keys and local nonces are all the design uses. At least five signers must be honest, which is to say $`f \le T - 5`$.

## Setting

A Nilas key is held by exactly $`T`$ signers. The adversary may corrupt as many as $`f`$ of them, and the coordinator besides. Nilas runs no rejection test, so every response betrays a little of the key. Each signer records how much it has revealed, and the key is retired before the leakage builds up. Any signer may be the only honest one, and to allow for this each holds a whole piece of the key: all five polynomials of $`\mathbf{s}_1`$.

In a group of 17 signers with 8 corrupt, nine honest signers each hide a whole piece, although one piece would do. The lattice problem needs five hidden polynomials, but it has no need for one party to hold all five. The variant uses a public matrix to spread the $`T`$ columns over the five positions of $`\mathbf{s}_1`$.

## Sharing the key by columns

The rows of the matrix $`\mathbf{D}`$ are indexed by the five positions of $`\mathbf{s}_1`$, and its columns $`\mathbf{D}_i`$ by the signers $`i`$. The entry in row $`j`$ and column $`i`$ is $`X^{ji}`$, with both indices starting at 0. Signer 2, say, has the column $`\mathbf{D}_2 = (1, X^2, X^4, X^6, X^8)`$.

Signer $`i`$ draws its column $`k^{(i)}`$ at key generation and a short polynomial $`r^{(i)}`$ for each nonce. It draws its short pieces of $`\mathbf{s}_2`$ and $`\mathbf{y}'`$ as in Nilas. Both the key and a response are sums over the signers:

```math
\mathbf{s}_1 = \sum_i \mathbf{D}_i k^{(i)}, \qquad \mathbf{z} = \sum_i \mathbf{D}_i \left( r^{(i)} + c k^{(i)} \right).
```

Multiplication by $`X^e`$ only rotates coefficients, leaving each term $`\mathbf{D}_i k^{(i)}`$ as short as $`k^{(i)}`$ and the sums short. Each signer can therefore send its polynomial $`r^{(i)} + ck^{(i)}`$ in the clear, as a Nilas signer does.

Here is why the key is still hard to recover. Taking any five columns of $`\mathbf{D}`$ gives a Vandermonde matrix in distinct roots of unity, invertible modulo $`q`$. This holds for up to 512 columns, the order of $`X`$. Fix five honest signers. Their five columns of $`\mathbf{D}`$ make up $`\mathbf{D}_\ast`$, and their five polynomials make up $`\mathbf{k}_\ast`$. The part of the public $`\mathbf{t}`$ that they hide is $`(\mathbf{A}\mathbf{D}_\ast)\mathbf{k}_\ast + \mathbf{s}_2`$, and $`\mathbf{A}\mathbf{D}_\ast`$ is again a uniform matrix of ML-DSA's dimensions. In this way any five honest signers carry the MLWE instance of ML-DSA-65. The conditioning of $`\mathbf{D}_\ast`$ does not enter the argument.

Using more than five columns is motivated by this. If the five polynomials of $`\mathbf{s}_1`$ were dealt directly to five parties, each corrupt holder would take one off the rank of the lattice problem.

The standard term for a matrix in which any five columns are invertible is *super-invertible*. MPC employs such matrices to extract $`T - f`$ random values from $`T`$ contributions ([Damgård and Nielsen, 2007](../../references.md#dn07), after Hirt and Nielsen, Crypto 2006), and [SPRINT](../../references.md#sprint) (section 2.4) and [Groth and Shoup](../../references.md#gs23) generate many Schnorr nonces with them. Monomial entries, which keep sums short, are the ones used by [Albrecht and Lai](../../references.md#al21) and [Pilvi](../../references.md#pilvi). This variant applies the matrix to the columns of one key.

## Masked public shares

A signer's *public share* is the contribution it makes to a public vector: for the key, $`\mathbf{A}\mathbf{D}_i k^{(i)}`$ plus its piece of $`\mathbf{s}_2`$, its part of $`\mathbf{t}`$; for a nonce, likewise, its part of the commitment $`\mathbf{w}`$. A single public share is an MLWE instance of rank one, an easy one to solve. This rules out opening $`\mathbf{t}`$ or $`\mathbf{w}`$ share by share: their sums may be revealed, but not the shares that go into them.

Each pair of signers has a pairwise key agreed through ML-KEM, with ciphertexts signed under the identity keys on the list. Each signer derives from its pairwise keys a mask for its public share, and summed over all signers these masks cancel. The technique is the one in [gated Flurry](../across/adaptive.md), which follows [Katsumata, Reichle and Takemure](https://eprint.iacr.org/2024/1033). In the case of a nonce, the signer rounds the masked share to ten bits.

In Nilas, before anything is opened, each signer sends a digest of its padded vector, and the pads are removed when all the digests have arrived. Masks spare most signers this step: the masked shares appear uniform whenever some honest share is missing. For a given nonce, $`f + 1`$ signers, the nonce's *committers*, pad their shares and send a digest, and the remaining signers do neither. The set of committers rotates from one nonce to the next. Each party derives it from the key's name and the nonce's number, and likewise for the key, and never takes it from the coordinator, who could otherwise leave every honest signer out. Among the committers at least one is honest, and until it opens the sum is hidden.

The key is assigned a set of $`f + 1`$ committers, who certify it: each of them signs the new key with an ML-DSA-65 signature, following FIPS 204 with no changes, under a context string that its identity key refuses for any other use. A verifier stores the list of parties and checks these certificates once when a key is new. It derives the committers from the key's name and accepts signatures from them only. A certificate covers the list, the signer set, the key's name, the key and its terms, such as its dates. It names no sender, so parties and verifiers refuse a list in which an identity key stands twice. From then on, each message means one signature check.

## Protocol rules

Drop either of the two rules below and the key is revealed.

- **A mask is used at most once;** reuse reveals the difference of two public shares. The mask is derived by a hash whose input includes the name of the key and a number, 0 for the key itself and rising from 1 for its nonces, and a signer commits under each number at most once. That name carries a fresh random value from each signer, and no signer accepts its value a second time.
- **Every honest signer answers an identical challenge.** Otherwise the product of $`\mathbf{A}\mathbf{D}_i k^{(i)}`$ and the difference of two challenges is revealed, with only the session's short noise to hide it.

The second rule is enforced by an *agreement check*. The request approved by a party contains the key's name, the number, the message, the committers' digests and the sum of the masked public shares. Every party sends $`f + 1`$ slots of 32 bytes under a second mask, keyed to that request, and each committer writes its opening into the slot reserved for it. The openings come out of the xor of all replies only if the honest parties all hold the same request. Our check is Flurry's version of the one in [Niot, Reichle and Takemure](https://eprint.iacr.org/2025/1941) and [Gargos](../../references.md#gargos). We shrink it to $`f + 1`$ 32-byte slots, because key, number and position identify each opening.

## Protocol

Each signer, like the signers of Nilas, maintains a [ledger](short-lived-keys.md#metering-the-leak-with-a-ledger) of how much its answers have revealed about its column. Column, ledger, nonces and unspent fresh values live in memory only. A restart drops them all and ends the key, since a signer that returns to an older state can repeat a mask or a nonce and show its column. A key and its signatures are produced in five steps.

1. **Key offer.** Spend this signer's fresh value first. Refuse unless it is listed, the signer set names $`T`$ distinct parties of the list, this signer among them, and the application accepts the set and the key's terms. A verifier tests the set in the same way. Form the key's name from the list, the set, the fresh values and the terms. Then draw the column and send its masked public share.
2. **Key opening and certification.** A committer's first step is to confirm that its digest appears on the list, and a committer that finds it missing withdraws from this key. Send the agreement check on the digests and the sum of the masked shares, strip the pads and assemble the key. Certifying is the job of the key's committers. Each does so only once its digest check and all openings have passed, and gets one attempt. Otherwise a committer can be led to certify the adversary's key. No other signer certifies.
3. **Commitment,** in advance. Draw a nonce, then send its public share masked and rounded.
4. **Reveal.** A signer reveals only after the openings of step 2 have passed, and it forms $`\mu`$ from the key that it assembled; otherwise the coordinator can forge. If the application approves the message for this run of the key, spend the approval, reserve space in the ledger and send the agreement check; a committer of this nonce does so only when it finds its digest listed. Reveal consumes the nonce, and a restart drops it, so it answers at most one request: two answers $`r^{(i)} + ck^{(i)}`$ and $`r^{(i)} + c'k^{(i)}`$ would give $`(c - c')k^{(i)}`$, and so the column, with nobody corrupt.
5. **Response.** Verify the openings against the digests of the request kept at Reveal, and compute $`\mathbf{w}`$ and the challenge $`c`$ from that request. Refuse a challenge that is heavier than the reservation, which then stays. Otherwise debit the ledger and answer once, with one polynomial.

A signer outside the set of committers cannot distinguish true digests from false ones. It certifies no keys, because the coordinator could steer it to a false key, and no party or application takes the key that it assembled as the group's before it has checked the certificate. The coordinator can also pick the challenge that such a signer answers. The true $`\mathbf{w}`$ of that nonce then never opens while the signer is uncorrupted, so the answer is one more noisy sample of its column, and the ledger records a charge for it. For this a nonce must answer only in the run that generated it: a nonce from another run answers under the true column with nothing reserved, and enough such answers give the column with nobody corrupt.

## Security

The goal is that, with at most $`f`$ signers of the key corrupt, a signature shows that every signer who was never corrupted approved the message. We sketch the argument, which for classical hash queries follows that of Nilas. The reduction guesses the key and five positions whose holders stay uncorrupted throughout. It needs five because the MLWE instance is placed in five honest columns. All the other parties compute with their true values, so an adversary that corrupts one of them, at whatever time, sees a genuine history; corruption may be adaptive.

For each nonce, the masks and the agreement check let one sum become public. This happens at Reveal, at the moment the last honest party sends its agreement check; that message fixes the request. The sum is the commitment of one virtual Nilas signer on the matrix $`\mathbf{A}\mathbf{D}_\ast`$. After Reveal the argument follows Nilas's steps: program the hash, draw all responses from one noisy copy, split off a standard secret, and embed the target.

The guess makes the reduction lose a factor $`\Phi = \binom{T}{5}/\binom{T-f}{5}`$. This factor is 49 for 17 signers of whom 8 are corrupt, and it becomes larger when fewer honest signers are spare. A second factor accounts for key names. In step 1 an honest signer offers one column for one key, and the coordinator chooses the key name under which each offer is used. [Nilas's second proof](nilas.md#security) keeps this factor out of SelfTargetMSIS; this design has no form for which that is shown.

## Cost

The saving lies wholly in the response. Most of the traffic is the commitment, because it is a sum of private vectors that must each be sent in full.

When there is a large surplus of honest signers, having fewer key holders helps. Limit the key to $`T'`$ signers with $`\ell`$ columns apiece, subject to $`(T' - f)\ell \ge 5`$. (The list of parties fixes these numbers, committers sign its name, and signers and the verifier confirm the bound. Failing that, a signature a committer made under a smaller $`f`$ counts at a verifier working with a larger one, for a key with as few as one hidden column, an easy lattice instance.) Parties outside this set send the agreement check, once for each nonce, and nothing else. Of 17 signers with 8 corrupt, 11 can each be given two columns. At least three of these 11 are honest, holding six columns between them. The roles rotate each time a new key is generated. For $`\ell = 5`$ and $`T' = f + 1`$ there is nothing to mask, and the design is Nilas on $`f + 1`$ signers and nothing more, the setup that [the side signer](../chain/side-signer.md) uses.

Against that alternative, column sharing saves on the response and pays for the agreement check, so the margin is small at best. In small groups, and during outages, it gains nothing. [Nilas on groups](nilas-groups.md) provides the same guarantee while sending less, because its signers derive their pieces from group seeds and its commitment is packed. [Masked groups](packed-seeds.md) and [mixed lots](mixed-lots.md) send even less, but under static corruption only. A list of $`f + 1`$ standard signatures is another way to send less, but there the verifier must read each signature.

## Limitations

This design sacrifices three of Nilas's protections.

- **No test of individual responses.** A signer's vector cannot be tested without removing its mask, and in the absence of that test nothing guarantees progress. For that reason one crash ends the key, and one cheater can spoil each session and stay unidentified. The reservation of a dropped session stays in the ledger, so dropped sessions deplete the key.
- **Long-lived pairwise keys.** An attacker who reads one signer's disk or process memory learns the signer's columns under every key on the list, past and future, so such a read counts as a corruption of that signer for all of these keys. Past keys are not safe before the old pairwise keys and the KEM key have been erased. If $`f + 1`$ stolen identity keys can act as committers, they can certify any key. [Copied memory](short-lived-keys.md#limitations-common-to-the-three-designs) discloses a column without any party being corrupt.
- **No veto at the response step.** When all parties have revealed, the one response still missing is the solution of a rank-one lattice instance, a problem far easier than a standard key. A party that withholds its response therefore gives a message only weak protection.

The agreement check also increases in size with $`f`$, and key generation has one round more than in Nilas.

## Related work

[Freshet](../chain/freshet.md) is another design that sends a fifth of the response. There it is a packed Shamir share on dealt nonces.

The columns constitute a ramp sharing with short shares: each share is smaller than the secret, and the secret is reconstructed by all holders together. Lagrange coefficients do not occur. The short sharings of lattice secrets that have been published are built instead for many signer sets, and their shares are no smaller than the secret. Examples are [SEC](../../references.md#sec26), the signer [LaTSEC](../../references.md#latsec) built on it, and [Hermine](../../references.md#hermine), which gives several shares.

[Partial trapdoors](../../references.md#allw25) divide the rank of a lattice among signers as the columns here do, but on the side of the rows. They do it by means of a Vandermonde matrix, for hash-and-sign signatures whose size grows with the threshold, as section 2.5 of [a survey](https://arxiv.org/abs/2608.26792) describes.
