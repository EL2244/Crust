# 17. Building on FAEST: two pitfalls and a repaired proof

One of FAEST's strengths is that others can build on it. Its proof system also applies to other statements, like those of NAEST, the watch-only design of [Chapter 16](16-naest.md). [The specification](https://faest.info/faest-spec-v3.0.pdf), by Carsten Baum and eleven coauthors, sets out its classical and quantum security proofs step by step.

Anyone who builds on it needs to keep two details that look like free choices: which counter a deterministic signer takes, and which secret comes first. FAEST as specified gets both right, but changing either can reveal the signing key. What makes the order matter also leaves a gap in the security proof, which [note 000006](../000006-faest/README.md#security-proof) repairs.

## How a signature hides its secrets

A signature proves knowledge of some *secret inputs* $w$, the *witness*: the signing key, followed by values from inside the AES computation. The signer draws a random *pad* $u$ of the same length, and publishes $w + u$, where addition is XOR. Whoever learns the pad learns the key.

To tie itself to the pad, the signer commits to one straight line for each of its bits. Line $i$ has a random intercept $V_i$, and its slope is the pad bit $u_i$. At the end of signing, a hash picks a *challenge* $\Delta$, and the verifier learns each line's value there:

$$Q_i = V_i + u_i \Delta.$$

One point on a line says nothing about its slope. Two points give it away. Here are three lines, with four-bit values, seen at two challenges:

| Line | At $\Delta = 0101$ | At $\Delta = 1100$ | So the pad bit is |
|--|---|---|---|
| 1 | 1011 | 1011 | 0 |
| 2 | 0011 | 1010 | 1 |
| 3 | 1110 | 0111 | 1 |

## A deterministic signer must take the least counter

Only some challenges are allowed, so the signer puts a counter into that last hash and tries 0, 1, 2 and so on until one works. The verifier accepts any counter that works, as Cloudflare Research's [vole-mole](https://github.com/cloudflareresearch/vole-mole) project notes.

It is tempting to split this search among threads, and take whichever answer arrives first. But FAEST may be run deterministically, and then the key and the message fix the lines. Sign one message twice, and let a different thread win. Both signatures verify, and together they show the same lines at two challenges, as [note 000006](../000006-faest/README.md#recommendations-for-signers) shows.

We made our signer pass over its first working counter, and recovered all 40 keys that we tried, each from two signatures ([`pitfalls.py`](scripts/faest/pitfalls.py)). FAEST's reference code accepts such signatures too, 1,000 of 1,000 ([`reference.py`](scripts/faest/reference.py)). [Aranha, Orlandi, Takahashi and Zaverucha](https://eprint.iacr.org/2019/956) describe this kind of attack on deterministic signatures, with a hardware fault to change the challenge. Here no fault is needed.

So a deterministic signer must take the least working counter, as the specified algorithm does. The same holds for a signer whose randomness is a stored secret, or can repeat. A signer with fresh randomness draws new lines until a value repeats on one message, which for 128 bits takes about $2^{64}$ signatures.

Note 000006 adds two rules a wallet should keep. No key may sign under both the fast and the small parameter set with randomness that can repeat, as it does in deterministic signing or with a stored secret. That note's theorems do not cover a key used under both sets, even with fresh randomness. A signer must also not accept its public key from a caller without checking it.

## The key must come first

A signature also contains linear combinations of the pad's bits, which the verifier uses to check consistency. Random *masks* are added to keep these from revealing anything.

Version 3 of FAEST makes signatures smaller with a clever way of committing to the masks. In effect, the signature carries them encrypted, and the encryption key is the first 128 bits of the pad. The vole-mole project found that this lets anyone check a guess at the first 128 bits of the secret inputs, and that knowing those bits is enough to remove the masks:

1. Subtract those bits from the published $w + u$, to get the first 128 bits of the pad.
2. Decrypt the masks.
3. Remove them from the linear combinations, which leaves linear equations in the secret inputs.

In FAEST, those first bits are the signing key, so whoever knows them has nothing left to learn.

NAEST is different, because its secret inputs are not all equally secret. They include both the signing key $k$ and the value $X$, which a wallet shares with the viewers who watch its addresses and with those who pay to them ([Chapter 16](16-naest.md)). NAEST writes $k$ first in its statement, and leaves the layout to implementers. With $k$ first, as in our code and our variant of NAEST, the three steps are open only to someone who already has $k$. But an implementer could easily take the order for a matter of taste.

Once a shared value comes first, the rest is linear algebra, and we carry it through to the key. When our signer and verifier put $X$ first, two signatures gave a viewer enough equations to solve for $k$ in every one of 120 trials ([Appendix L](appendices/l-faest-proof.md#key-recovery-from-a-reordered-witness)). A shop's web server could wait for two spends, and then take every output that it watches. A stealth payer would also learn $k$, once two of their payments were spent. Randomized signing does not help.

One signature already gives the viewer 512 equations, so the first spend should not be counted as safe. And the owner of stealth addresses publishes $X$, so with $X$ first anyone could link every spend to that owner.

So in any use of this proof system, the first 128 bits of the secret inputs must be unguessable, a condition that vole-mole states. They must be unguessable even to those who know some of the other secrets.

## The gap in the proof, and its repair

The security proof in FAEST's specification shows that signatures do not help a forger, by simulating them without the key. In one step, it replaces the published $w + u$ with a random string, and says that nobody could tell the difference.

vole-mole points out that a party who knows the key can tell. They subtract it from that string to get the start of the pad, and decrypt the masks as above. The masks are encoded redundantly, so the result is consistent before that step and nonsense after it.

One can instead read the step as choosing the pad to match the random string. Then the step is sound, but a later one, which treats the hash inputs needed for decryption as random, fails for the same reason. This is no attack, since it takes the key. But on either reading, one step needs another argument.

The same observation supplies one. Decrypting means calling a hash function on an input from which the key can be read off, so a forger who notices the simulation has given the key away. From this, vole-mole concludes that the classical theorem survives, at a loss linear in the number of hash queries. [Note 000006](../000006-faest/README.md#security-proof) carries out the repair at essentially no cost to that bound, and uses it as the basis of a tighter proof. A quantum query cannot be read, so there the simulator computes its answer from the key that the query contains. None of the figures in [Chapter 15](15-faest.md#what-each-relies-on) differs after the repairs.

[Appendix L](appendices/l-faest-proof.md) gives the details of the key recovery, a change that makes the order free, and a list of the repairs this note depends on. [Appendix J](appendices/j-measurements.md#security-bounds) evaluates FAEST's bounds.

---

[Contents](README.md#contents)
