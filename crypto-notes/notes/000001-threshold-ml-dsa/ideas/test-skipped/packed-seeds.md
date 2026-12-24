# Masked groups: Nilas on groups with masks on larger groups

Below is a sketch of *masked groups*, a variant of [Nilas on groups](nilas-groups.md) with a second family of seeded masks. It is an idea rather than a finished design.

In Nilas on groups, the proof hides the key under only one group, and part of the signers' bytes go to a lock that binds all signers to one challenge. Both costs come from the same source, namely that the honest signers send more values than the coordinator needs. Masked groups cover this surplus with masks on groups of $`\kappa + 1`$ signers, which leave the coordinator's sums unchanged. As a result, every group with no corrupt member contributes to the noise that hides the key. Since each signer derives its masks from its view of the session, the derivation also takes over the lock's role without adding any bytes. We first recall the parts of Nilas on groups that this construction needs.

## Nilas on groups

Signer sets are drawn from one list of parties. Each key is used by exactly $`T`$ signers. At most $`f`$ parties on the entire list may be corrupt; they are chosen before the run (static corruption). The coordinator, which collects the messages, may also be corrupt.

Each pair of parties shares a *pair key*, agreed through ML-KEM-1024. Groups of $`\kappa`$ signers share seeds. Each group derives from its seed a *piece*, meaning a short part of the key and of the nonce that is known only to that group. The key and the nonce are the sums of all pieces.

Since the coordinator needs only the sum of the signers' responses, no signer sends its full share. Each signer splits its share into rows and sends one value per row. The coordinator reads each row through a few fixed weighted sums of the values it receives, with as many sums as the row holds values. For 17 signers a row holds four values, which means that a signer sends a quarter of a vector.

Among 17 signers with 8 corrupt, the nine honest ones send nine values on each row. Four values' worth of these go into the coordinator's four sums. The remaining five reveal information about the pieces. This is why the proof of Nilas on groups can hide the key under only one of its 44 groups. A signer that answered two challenges with the same nonce would reveal even more. To prevent that, Nilas on groups devotes part of its bytes to a lock that binds all signers to one challenge.

## Masks on groups of $`\kappa + 1`$ signers

A small example has five signers, two of them corrupt, with a piece on each of the ten pairs and each vector cut into rows of two values. The coordinator reads the shares $`x_i`$ of a row through the two sums $`(\sum x_i, \sum Y^i x_i)`$, where $`Y`$ is a fixed power of the ring variable $`X`$ (here $`X^4`$). On each row the three honest signers send three values, one more than the two sums need. That third value leaks information about the pieces.

In addition, each triple of signers is given a seed. Up to a factor, only one vector on three positions makes both sums zero. For positions 0, 1 and 2 it is $`(Y, -1 - Y, 1)`$. Each triple adds a random multiple of its vector to its three shares. The sums stay the same, while the honest triple's mask makes the third value uniform. With these masks in place, the honest signers reveal only the sum of the pieces held by the three honest pairs. The key is now hidden by three tenths of the noise, up from one tenth.

The general case puts pieces on groups of $`\kappa`$ signers and masks on groups of $`\kappa + 1`$. A *family* is the set of groups that carry pieces. The fraction of the noise that hides the key is at most the fraction of groups with no corrupt member, $`\binom{T-f}{\kappa}/\binom{T}{\kappa}`$. With 17 signers, 8 of them corrupt, and $`\kappa = 4`$, and with pieces on all 2,380 groups, this fraction is $`126/2380`$, roughly $`1/19`$, which is close to Nilas's $`1/17`$. Families with fewer groups hide less.

## Masks derived from the view

A corrupt coordinator could present different messages, or different sums of commitments, to different signers, and so make them answer two challenges on one nonce. Each group guards against this by deriving its masks from its seed and from the signer's *view*. A view is the hash of the key, the index $`j`$ of the nonce, the message and the sum of the commitments. Deriving masks from the view is borrowed from [Espitau, Katsumata and Takemure, 2024](https://eprint.iacr.org/2024/496) and [Katsumata, Reichle and Takemure, 2024](../../references.md#krt24), who also mask the commitment.

Honest signers who share a view form a *class*. The notion is used in the proof of [Gargos](../../references.md#gargos), which adapted it from [Twinkle](../../references.md#twinkle). Masks cancel within a class, never across classes. With nine honest signers and groups of four:

- a class of five or fewer sends uniform values only, as uncancelled masks hide all that it sends;
- a class of six or more, termed *large*, shows part of one response;
- two large classes would need twelve honest signers between them, more than the nine available, so no nonce is answered under more than one challenge, assuming that all implementations derive the same challenge from any one view, bit for bit.

In general a class is large from $`T - f - \kappa + 1`$ members on, so the design needs $`T - f \ge 2\kappa - 1`$ to rule out two large classes. With nine honest signers this caps $`\kappa`$ at five: in groups of six, classes of four and of five would both reveal.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/side-masked-classes-dark.svg">
  <img src="../../figures/side-masked-classes.svg" width="640" alt="Nine honest signers answer on one nonce in two views. Split five and four, all nine replies are uniform under their masks. Split six and three, the class of six shows one of four directions of its response and the class of three shows nothing. All nine in one view show the whole response.">
</picture>

**Figure 1.** Groups of four among 17 signers, 8 of them corrupt. A class shows through its masks only from six members up, and nine signers are too few for two such classes.

## Signing session

The views decide the classes, and a hash chain keeps the challenge fresh. Each signer maintains a hash chain whose published end identifies the signer's run. The chain's links are consumed in order, link $`j`$ going to nonce $`j`$. The pad on commitment $`j`$ is derived from link $`j`$, and sending that link opens the commitment. The [late shift](../test-hidden/moulin-two-rounds.md#public-commitment-with-a-random-shift), a short public vector that shifts the nonce, is computed by hashing the links of all signers. Until the last honest link is sent the shift is unknown, so the challenge is fresh from that moment on.

1. **Seeds**, once for a given signer set. From their pair key, two members of a group derive its seed, and one of them wraps the seed for the other members.
2. **Key generation**, before any message. Each signer starts a run on a fresh chain. The name of the key hashes the signer set and the $`T`$ published ends, and a signer joins only if its own end stands at its place. Pieces and the masks of commitments are derived from the seed, this name and the index $`j`$, with $`j = 0`$ for the key, and views hash this name too. A run lives in the memory of one process and is never stored or restored. Seeds outlast keys and can be derived again from the pair keys on disk, so without these rules a nonce could come back under a second challenge and reveal the key. Commit to the share of $`\mathbf{t}`$, send each other signer a MAC under the pair key as a tag on the name of the key, the sum, the sender and the receiver, and open. A signer goes on only with a valid tag on its own sum from every other signer, since otherwise a late sum could fix part of a key that it vouches for. After opening, $`f + 1`$ signers vouch for the key, each by an ML-DSA-65 signature under its identity key. The verifier stores the list of parties, with its parameters and the digest of their KEM keys, and checks the vouches once for each key. For each later message it checks one stock signature.
3. **Commitment**, before the message. Under the pad of link $`j`$, send the masked, rounded share of $`\mathbf{w}`$.
4. **Reveal.** On approval, bind index $`j`$ to the message and the sum, never more than once, and release link $`j`$.
5. **Response.** After checking that there are exactly $`T`$ links, a valid one from every signer, and forming the challenge $`c`$, send the share of $`\mathbf{y} + c\mathbf{s}_1`$ under the view's masks. If some signers were shown an extra entry, their challenge would become $`c'`$ while the view stayed the same. The masks would cancel regardless, and the decoded response would pick up an additional $`c' - c`$ times their key shares, concealed by nothing except the nonce's noise.

## Security argument

The argument is a reduction to the proof of Nilas. Of the keys that honest parties start, the reduction guesses one. ML-KEM hides the seeds of groups with no corrupt member, and their masks make every honest share uniform save for three kinds of value:

- $`\mathbf{t}`$;
- each $`\mathbf{w}`$;
- the response of the one large class belonging to each nonce.

The hidden pieces add up to one Gaussian key and, for every number $`j`$, to one Gaussian nonce. By the time the last honest link goes out, all classes are fixed, and the reduction programs the hash for the large class. The rest of the argument is [Nilas's proof](../../proofs/nilas.md), with one virtual signer in possession of these sums.

The argument assumes MLWE and SelfTargetMSIS at the very parameters of ML-DSA-65 (rung 2 of [the ranking of assumptions](../ground/assumptions.md): the lattice problems of ML-DSA-65 itself). The number of keys that honest parties start enters the bound as a factor. The pair keys are secured by ML-KEM-1024, and the vouches by ML-DSA-65. Hash queries are treated as classical. Corruption is static. Extending the argument to adaptive corruption by a guess of the corrupt set would lose 15 to 16 bits among 17 signers.

No record of answered challenges is kept, given that the challenge of the large class never reaches a signer outside it. Rather, the argument turns to a tail bound taken over as many challenges as there are links in the chain. This means a dropped session uses up one link, and sessions may overlap.

## Comparison with Nilas on groups

In contrast to Nilas on groups, masked groups allow contributions from every honest group, put no bytes toward a lock and keep no record of answered challenges. The byte saving is small, and it is available only where a signature is not required to attest every honest approval.

By an *approval* we mean step 4: a signer binds a nonce to a message. Part of a response is already revealed by a large class of six, and we do not claim that the rest is hard to find. This explains why a signature attests six of the nine honest approvals, or five with groups of five.

An extension, also a sketch, attests all nine approvals through *tags on the view*. Each signer also sends a MAC tag on its view to $`f + \kappa`$ of the signers, who act as checkers and are fixed by a rule on $`j`$ alone, never by a request. A checker answers only if it holds a valid tag on its own view from every other signer. A tag names its sender and receiver, or a checker would take its own tag back as another's. In that setting the extension is more expensive than Nilas on groups, which tolerates adaptive corruption besides.

Computation adds to the cost of masked groups. Each party holds many seeds and, before every message, computes masked commitments. A signer takes in more bytes than it sends out. When outages are frequent, the cheaper choice is Nilas on groups or a list.

## Limits

This design uses short-lived keys. Keys are generated again and again, for signer sets that all come from one list of parties. The limits of [all short-lived keys](short-lived-keys.md#limitations-common-to-the-three-designs) apply here, and this design has more:

- Disks and seeds are long-lived. If an adversary reads a party's disk, that party is corrupt for every key of the list, past and future. A read of one run's memory corrupts it for every key of that signer set, and for the whole list while pair keys are in memory. In Nilas, reading a run affects that run's key and nothing more. Nilas on all 17 tolerates 16 corrupt signers; this design tolerates 8. An adversary holding any $`f + 1`$ stolen identity keys can certify a key of its choice.
- The key does not survive the loss of one signer, and one cheater can spoil every session and every key it takes part in. The design identifies no party.
- The count of classes does not survive copied memory. A process that returns to a pre-Reveal state can join two classes. For groups of four, three of these processes supply the nine honest signers with the twelve places that two large classes require, and a single nonce receives two challenges. For groups of five, one such process is already enough. The argument above covers no return at all.
- A family with fewer groups must be checked on each of the $`\binom{T}{f}`$ honest sets, which confines it to about 25 signers, and it is valid only for the $`T`$ and $`f`$ of that check. Each honest set must contain enough whole groups with pieces, and the masks of the groups inside it must span all vectors on which the coordinator's sums are zero.

## Related work

When each group of a combinatorial design (each of its blocks) shares a seed, the result is the generalized pseudorandom secret sharing of [Benhamouda et al., 2021](../../references.md#gprss) (section 3), for uniform values. In their section 3.6 they add polynomials that pack zeros, following the zero sharing of [Cramer, Damgård and Ishai](../../references.md#pw-prss) (section 4). Seeds on the shortest codewords, with a rank test, originate with [Gilboa and Ishai](../../references.md#gi99), in the formulation of Benhamouda et al. (section 3.2). [Bendlin and Damgård, 2010](../../references.md#bd10) derive short noise from such seeds, and the threshold Schnorr scheme [Arctic](../../references.md#arctic) obtains its nonces the same way.

[Flurry](flurry.md#key-sharing-and-masked-responses) is the source of the session and of the credit for all honest noise. There, long shares are sent under masks. Flurry takes its masks from [threshold Raccoon](../../references.md#raccoon-t), in whose proof a single honest nonce hides the key. Noise that sums under masks can be found in [Kairouz, Liu and Steinke](../../references.md#kls21). The counterpart of these masks in packed Moulin is [a mask as wide as the committee](../test-hidden/moulin-packed.md#full-degree-masks). The late shift follows [Shoup](../../references.md#shoup23) and, before that, [Groth and Shoup](../../references.md#gs21-presig) for ECDSA.

[SPRINT](../../references.md#sprint) and [Escudero et al.](../../references.md#eksv26) both pack many Schnorr or ECDSA signatures, the latter with the same number of parties. The sharing points of [Albrecht and Lai, 2021](../../references.md#al21) and [Pilvi](../../references.md#pilvi) are powers of a root of unity. [Freshet](../chain/freshet.md) packs the response using dealt nonces. [Columns](columns.md) handles this setting using only pair keys. With a long-term key and an honest majority, [packed responses](../test-split/packed-responses.md) transmit the low part of the summed response as packed shares.
