# Obstacles to a longer life for flooded keys

[Whiteout](flooding.md) swaps the rejection test for noise flooding, and flooding puts a cap on the number of signatures under one key. The ideas collected here aim to raise that cap or to lower communication, but none gets rid of the cap.

## Flooding with jointly secret signs

The cap shrinks as $`T`$ grows because corrupt signers know the part of the noise they contributed. The idea here is to hide the noise from the signers themselves. After opening the square of a shared uniform $`x`$, the parties can compute shares of the sign $`x/\sqrt{x^2}`$, which is hidden from any $`T - 1`$ of them ([Damgård et al., 2005](https://eprint.iacr.org/2005/140)). If each nonce coordinate includes a few such weighted signs and the parties keep a shared log, the cap would, granted a conjecture on non-Gaussian hints, stop shrinking with $`T`$.

Two problems stand in the way. First, a proof would need Hint-MLWE for non-Gaussian noise. Second, the signs are the expensive component of a joint nonce fit for a rejection test, and such a nonce does away with the cap entirely. Moulin assembles [its nonce](../test-hidden/nonce-from-signs.md) out of the same signs.

## Importing a standard key

Because a key from standard ML-DSA key generation has coefficients of standard deviation 2.58 and no margin for leakage, [the remaining uncertainty](../../proofs/flooding-limits.md#2-an-imported-key) for $`T - 1`$ corrupt signers is narrower than ML-DSA-65's secret distribution from the first flooded session onward. While the public key determines $`\mathbf{s}_1`$, the error can vary within the slack of $`\mathbf{t}_0`$. That leaves room to add a short random vector to both $`\mathbf{t}`$ and $`\mathbf{s}_2`$ and to publish only the new $`\mathbf{t}`$.

Doing so helps only if neither the old $`\mathbf{t}`$ nor any signature under it was ever published, a history that [no protocol can check](../../proofs/flooding-limits.md#2-an-imported-key) when the holder is a classical program with no trusted device.<sup>proof</sup> A standard key is accepted, with no cap, by designs that run the rejection test on a joint nonce. Proofs cover import from an honest owner for [Nunatak](../../proofs/nunatak-import.md#2-the-game-and-the-theorem) and for [Gyre](../../proofs/gyre-options.md#2-import-of-a-stock-key) (not implemented).

## Relaxing the signature format

With a larger hint budget, the second nonce can be several times wider. Because the published proofs ([Kiltz et al., 2018](https://eprint.iacr.org/2017/916); [Barbosa et al., 2023](https://eprint.iacr.org/2023/246)) analyse a verifier with no limit on hints, they remain valid, as a limit only shrinks the set of accepted signatures. In section 3 of [Berman et al., 2024](https://eprint.iacr.org/2024/1660), the limit is already dropped.

The verifier that results is no longer the standard one. Without any change to its format, ML-DSA-87 gives similar room to a narrower key at category 3; such a key resembles a category 5 key but lacks its strength. None of these changes removes the cap, though each raises it. Such changes are studied further on [a separate page](../walls/more-room.md).

## Delegating the commitment

Each [Nilas](nilas.md) signer sends both a commitment and a response. Parties holding seeds in common with a signer could generate the nonce for it and send the commitment in its place.

*Two outside parties.* Each samples half of the nonce and opens its commitment a single time, after $`T`$ approvals. It then publishes its half under masks derived from the request and from seeds it shares with the signers, and tags the request to each signer, who tests both tags and both openings before answering. The goal is stateless signers; in return, each outsider maintains a leakage counter that must never be rolled back. Each mask serves one request, and each approval binds the complete request, or $`T - 1`$ signers and one outsider can move approvals to another message. A proof of security is open. Since the two outsiders jointly know every mask, they can obtain $`c\mathbf{s}_1`$ from [one session](../../code/calc/security/attacks-outsider-makers.py). If parties can learn the key, they might as well hold it, and at that point the signers [merely approve](../test-split/two-halves-wider.md).

<a id="helpers-among-the-holders-make-the-nonce"></a>*Helpers among the key holders.* At 13 of 25, the other holders could generate the nonces. At equal value widths this redistributes the traffic without reducing its total.

[A general argument explains why](../../proofs/lower-bounds/plain-sums.md#2-theorems).<sup>proof</sup> The argument assumes that nonce pieces are independent of one another and of $`\mathbf{A}`$, that senders are fixed in advance and erase nothing, and that each value sent for $`\mathbf{w}`$ is an image of pieces its sender knows. Each coefficient of $`\mathbf{A}\mathbf{y}`$ depends on every piece of $`\mathbf{y}`$. It follows that, for any single coefficient of $`\mathbf{w}`$, the parties that send values for it know all of $`\mathbf{y}`$ between them, and one signature reveals $`c\mathbf{s}_1`$ to them. With $`f`$ corruptions, every coefficient of $`\mathbf{w}`$ formed as a plain sum needs $`f + 1`$ senders. The senders at one coefficient of $`\mathbf{z}`$ can run their step on one nonce under many challenges and recover one polynomial of $`\mathbf{s}_1`$, so these coefficients need $`f + 1`$ senders too, or the key falls to rank 4. Both counts are those of Nilas on $`f + 1`$ signers. The theorem is about the number of values; it says nothing about bytes.

Values used for several coefficients ([Nilas on groups](nilas-groups.md)) or several attempts ([mixed lots](mixed-lots.md)) can bring the count down. [Helped Nilas](nilas-helped.md) keeps what is useful in the idea. Since commitments are public, helpers can send them in advance and then go offline.

## Smaller ideas

- *A decoy key for each party that biases its nonce.* With exact local rejection and $`T \lt N`$, and with a corrupt signer or sets of $`T + 1`$ admitted, the key is recovered by [averaging over several signer sets](../../proofs/flooding-limits.md#1-decoy-keys).
- *A public acceptance rule on flooded responses.* When the nonce is Gaussian and the rule depends only on the response, hiding a fixed fraction of the information lowers the pass rate [exponentially in the dimension](../../proofs/lower-bounds/leak.md).
- *An interactive multisignature under summed keys.* All parties use a single common matrix $`\mathbf{A}`$, register short keys along with a proof, and flood in the manner of Whiteout, producing one standard signature under the sum of the signers' keys. Because the signer set must be named before the challenge, the quorum that responds first cannot be the one that signs. Each key also has a cap.
