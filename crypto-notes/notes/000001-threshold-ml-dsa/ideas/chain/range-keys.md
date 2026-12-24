# Range keys: robust signing with short-lived keys

Range keys give validators a way to put a standard ML-DSA signature on each finalized block in three rounds. If the coordinator is honest, signing continues while fewer than a third of the validators send false data or go silent. The construction draws on [Nilas](../test-skipped/nilas.md) and on the setting of [a group key on a chain](group-key-on-a-chain.md).

A signer that runs [alongside consensus](group-key-on-a-chain.md) should tolerate the same faults as consensus, under which $`f`$ of $`N = 3f + 1`$ validators may at any moment send false data or go silent. [Nilas](../test-skipped/nilas.md), our signer for short-lived keys, halts if even one signer does so. [Gyre](../test-opened/gyre.md) and [robust Frazil](../test-hidden/frazil-robust.md) are robust signers that keep signing, but they carry the cost of a nonce that no party knows and of a rejection test.

Range keys join features of both kinds. Under a [short-lived key](../test-skipped/short-lived-keys.md) no rejection test is needed, and signing is linear as a result. If more than two thirds of the validators are honest, error correction can open linear values on Shamir shares even when some of the shares are false. The committee deals one key and its nonces up front, for a range of block heights. Either $`f + 1`$ vouches or [a root key](../test-skipped/nilas-root.md) certifies the key.

## Dealing and the bound on signatures

Each validator takes the role of a dealer, following [Pelican](https://eprint.iacr.org/2024/959). It draws short vectors $`(\mathbf{x}, \mathbf{x}')`$, called contributions, and commits to each image $`\mathbf{A}\mathbf{x} + \mathbf{x}'`$ the way Nilas does. The matrix $`\mathbf{A}`$ comes from a seed that nobody chose. It shares $`\mathbf{x}`$ on polynomials of degree $`f`$, encrypts each share under ML-KEM and routes the shares through an untrusted coordinator. It shares the opening of the commitment as well, so that any $`f + 1`$ validators can open the commitment and no dealer is able to withhold it.

The key is the sum of $`f + 1`$ contributions, each from a different dealer: nine of them when there are 25 validators. Every nonce is built the same way. Each of these sums, then, contains one contribution that is honest and unknown to the adversary. The proof for short-lived keys needs nothing more.

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../../figures/range-chain-dark.svg">
  <img src="../../figures/range-chain.svg" width="640" alt="A chain of blocks is cut into ranges of heights. For each range the validators deal one key and its nonces ahead of time, a fixed root key signs a certificate for that key, and each block then spends one nonce.">
</picture>

**Figure 1.** A key and its nonces are dealt just once for a range of heights, and one nonce goes to each block.

There is no shared counter among the validators. Since a key is never used with more nonces than were dealt with it, the dealing puts a limit on the number of signatures. Shares exist only in memory, so restoring a disk cannot lead to a nonce being reused. The validators do account for leakage, through running sums of what the challenges have revealed. Each nonce has a number. A validator adds in every challenge it has seen, and for each lower-numbered nonce whose challenge did not reach it, it adds the worst case. If a validator answers for nonce 7 without having seen the challenge for nonce 3, it counts nonce 3 at the worst case. In this way a validator's sums never fall below the true ones, no matter what the coordinator withholds. It sends no share once its sums would exceed [the budget](../test-skipped/short-lived-keys.md#metering-the-leak-with-a-ledger).

## Signing

The signature on a finalized block is built in three rounds.

1. **Echo.** For nonce number $`j`$, each validator approves the block and will approve no other block for that nonce. It sends a MAC on that choice to each of the other validators, and waits for $`N - f`$ echoes before going further. Two such quorums always intersect in an honest validator, and this is what limits each nonce to one message. From two responses on one nonce the key could be recovered.
2. **Open.** Validators distribute their shares of the openings of the $`f + 1`$ contributions from which the nonce is formed. After checking these against the dealers' digests, a validator reconstructs $`\mathbf{w}`$ and computes $`c`$. The digests and the sum of the committed images of each nonce are fixed with the key, by echoes during key generation. All validators that answer therefore compute the same $`\mathbf{w}`$. Two different values would put two challenges on one nonce and reveal the key.
3. **Answer.** The validators send their shares of $`\mathbf{y} + c\mathbf{s}_1`$. From $`2f + 1`$ correct shares the coordinator decodes $`\mathbf{z}`$, even if up to $`f`$ false ones are mixed in.

Safety holds whether or not dealt values are checked for correctness. An honest share of $`\mathbf{z}`$ is a point on the polynomial of the honest contributions, plus values of the corrupt dealers' choosing. Progress is the only reason for the checks, which allows them to be cheap:

- The degree is tested by a random combination.
- A validator that has received bad shares complains by publishing a one-time ML-KEM key that can decrypt only that dealer's signed message to it. Anyone who is shown the dealing can then rerun the failed check. A message that fails the dealer's signature draws no complaint, so a coordinator cannot provoke one by changing a message, and no complaint of an honest validator opens the shares of an honest dealer.
- A hash selects spare contributions, which are opened and spot-checked for shortness, and so never serve in the key or a nonce. Any dealer caught with a bad contribution is excluded.

## Security

Since $`f + 1`$ vouches include an honest one, an honest validator took part in the session that made the key. A validator vouches only once $`N - f`$ validators have echoed the plan that fixes the key's contributions and their sum. Otherwise a coordinator could open the key with the others and then hand this validator a sum that leads to a key of the coordinator's own. After the channels are replaced by ideal ones, one honest contribution sits in the key and one in each nonce, and all other terms are fixed before each opening. The resulting view is that of a single honest signer, and from there the argument proceeds as for Nilas. A signature is considered a forgery if its message was echoed by fewer than $`N - 2f`$ honest validators (nine of 25).

## Comparison with other robust signers

Range keys achieve robustness with linear signing. Robust Frazil and Gyre cannot escape the cost of the rejection test. With range keys, the dealing bears that cost, and the dealing grows with $`N`$. Each range needs a new dealing and a new certificate that clients must follow. Robust Frazil instead signs under one long-term key.

## Limitations

- After a restart, a validator no longer has its shares. If $`f`$ other validators are silent, the remaining shares are not enough, and blocks are stalled until a new dealing.
- The key can be recovered from the memories of $`f + 1`$ validators. For $`N = 3f + 1`$ there is a second route to it: $`f`$ corrupt validators together with one copied process, or with one process whose seeds repeat. Theft of any $`f + 1`$ identity keys allows any key to be certified for any range. A validator whose process is read during key generation can be [led to vouch for a false key](../../specs/range-keys.md), and it counts among the $`f`$ in all sessions on the list.
- Bit-for-bit agreement among all builds is mandatory. The name of a session holds the parameters and a revision, and no step tests the rest, so a build that changes a step must take a new revision. If two builds arrive at different challenges, their answers share a nonce. A coordinator with $`f`$ corrupt validators learns the key as soon as one validator runs a different build. If $`f + 1`$ validators run each build, the coordinator needs no corrupt validators to read the key. A hardware fault that changes the challenge at one validator acts as another build, and the proofs do not cover faults.
- Progress depends on an honest coordinator, from key generation on, on authentic links to it, and timely replies and complaints ([Theorem P](../../proofs/range-keys.md#2-theorems)). Safety needs none of these. A key from a faulty coordinator can stop within its range without any cheater being identified. This can also happen to a key generated while an honest dealing arrived late. Even failed sessions count toward the [bound on forgeries](../../proofs/range-keys.md#2-theorems), so a validator should take part in only a limited number of them, or a coordinator that forces fresh sessions over and over will weaken that bound.
- The usable life of a key can be cut short by an adversary:
  - A nonce left unfinished is charged at the worst case forever.
  - A dishonest coordinator can combine one honest share with the corrupt ones into a signature and withhold the challenge from all other validators.
  - Cheaters can withdraw from dealing.
  - A bad contribution that escapes the spot check spoils an attempt or the whole key.

  Assigning one key to each leader would confine a faulty leader to that key. Safety and progress of that variant are open.
- The root key also has to be robust, and it is subject to all [limitations of a root key](../test-skipped/nilas-root.md).
- A block can carry several signatures, since $`f + 1`$ shares of the last round give $`\mathbf{z}`$ and a retry takes a new nonce.

## Related work

Clients get the same result at lower cost from [Nilas alongside consensus](side-signer.md), but without robustness. [Tested batches](robust-lots.md) stretch few dealings into many nonces. A variant for asynchronous networks would restore the shares of validators wronged by a dealer. Its commitment would be half-opened, part of $`\mathbf{w}`$ being opened before the message. This variant relies on a distinct MLWE instance whose parameters are not those of ML-DSA.

The online step is the one in [TALUS](https://arxiv.org/abs/2603.22109v5): summed nonces on Shamir shares, no test on secrets, and a bound on the number of signatures under a key. TALUS signs in two rounds under an honest majority, attaching each nonce to one signer set. Our argument descends from that of [threshold Raccoon](https://eprint.iacr.org/2024/184), through Nilas. From Pelican, designed for the verifier of [Plover](../../references.md#plover), we borrow three elements: dealing by all parties, complaints, and decoding with a corrupt third. Pelican proves with a random projection that each dealt value is short; we settle for spot checks. The ECDSA service of [Groth and Shoup, 2022](https://eprint.iacr.org/2022/506) has numbered nonces prepared in advance, and the echo round is [Bracha's](https://doi.org/10.1145/800222.806743). Sharing a short seed in place of a long value has its roots in [Krawczyk, 1993](https://link.springer.com/chapter/10.1007/3-540-48329-2_12) and in [secure aggregation](https://eprint.iacr.org/2017/281). The share repair is that of [hbACSS](https://eprint.iacr.org/2021/159), and the noise flooding that of [Agrawal, Stehlé and Yadav, 2022](https://eprint.iacr.org/2022/634). [Kelsey, Lang and Lucks, 2022](https://eprint.iacr.org/2022/241) impose a related bound (section 1.1): all $`2^d`$ one-time keys are generated when the key is, and the key's signatures can never outnumber them.
