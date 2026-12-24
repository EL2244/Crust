# Appendix L. The start of the witness in FAEST's proof system

This appendix goes with [Chapter 17](../17-faest-pitfalls.md), and is meant to be read beside [version 3.0 of the FAEST specification](https://faest.info/faest-spec-v3.0.pdf), whose numbering it follows. The notation is taken from [note 000006's proof paper](../../000006-faest/faest-v3-security/paper.pdf). Sizes are for security category 1. The *witness* $w$ is the string of secret inputs, and in FAEST it begins with the signing key $k$.

We show what the start of the witness reveals, recover keys from a reordered witness, remove the dependence on the order, and list the repairs to the specification's proofs that Appendix J depends on.

## What the first 128 bits reveal

A signature contains $d = w + u$, where the pad $u$ is a random string that the signer has committed to. Write $d[0,128)$, $w[0,128)$ and $u[0,128)$ for their first 128 bits.

Ten masks of 128 bits each hide the signature's other responses. Version 3 commits to them through 312 *gates*, in the manner of a garbled circuit. For each gate $e$, the signature holds a one-bit linear function of each mask, encrypted with

$$H_5(\mathit{iv}, e, L'_e) + H_5(\mathit{iv}, e, L'_e + u[0,128)).$$

Here $H_5$ is a hash function, and the verifier knows the signature's IV and the label $L'_e$ (Figure 6.2, lines 22–26, and Figure 6.3, line 24). The remaining label is the *hidden* one.

Since $u[0,128) = d[0,128) + w[0,128)$, whoever knows $w[0,128)$ can decrypt, and the redundancy of the 312 functions confirms a guess. Cloudflare Research's [vole-mole](https://github.com/cloudflareresearch/vole-mole) project found this test, and that a correct guess recovers the masks (its pull request 56). It also showed that this unmasks the consistency check's response $\tilde{u}$ and the coefficients of the constraint check (pull request 57).

The 312 functions have rank 127 ([`pitfalls.py`](../scripts/faest/pitfalls.py)). So their values give all but one bit of each mask. The response $\tilde{u}$ then gives 512 linear equations in $w$ and the ten missing bits.

## Key recovery from a reordered witness

NAEST ([Chapter 16](../16-naest.md)) derives a wallet's addresses from a value $X$ that its signing key determines. In NAEST and in [our variant](k-naest.md), a *viewer* watches a wallet without spending. It knows $X$ and, in the versions that have one, each address's per-output key $J$. A payer who derives a stealth address knows the same for the addresses that they pay. That leaves at most 960 unknown bits in the witness, and they are the same at every address. Two signatures give 1,024 equations in these and the 20 missing bits of the masks.

We tried this at full size against [our own implementation](j-measurements.md#how-we-measured), with two randomized signatures per trial ([`pitfalls.py`](../scripts/faest/pitfalls.py)):

| The witness begins with | Trials | Recovered $k$ |
|----|--:|--:|
| $X$ | 120 | 120 |
| $J$ | 80 | 80 |
| $k$ | 120 | 0 |

With $k$ first the procedure stops at once, since neither $X$ nor $J$ opens the gates. With $X$ first, anyone who knows $X$ also recognizes every spend, since the gates confirm it.

## An offset independent of the witness

Any other use of this proof system likewise needs an unguessable $w[0,128)$. With randomized signing, prepending 128 fresh random bits to the witness provides one and adds 16 bytes per repetition.

More cheaply, those bits can equal the first 128 bits of the pad. Then $d$ begins with zeros, which need not be sent, and the cost is 16 bytes for each repetition but one. This is vole-mole's repair: the offset between a gate's two labels comes from rows of the commitment that carry no witness. We keep those rows in the consistency check. Pull request 57 argues zero knowledge for such a layout.

The second form is the first, conditioned on $d[0,128) = 0$. In the first form, only the bit constraints involve the added bits, and any bits meet them. Also $d[0,128)$ is uniform and independent of $u$, so the condition leaves the distribution of $u$ unchanged. In both, the offset is independent of $d$ and of the rest of the witness. The condition has probability $2^{-128}$, so a bound for the first form does not pass to the second through it. A forgery in the second form is one in the first, which carries soundness over. For hiding, the first signer may as well draw $d[0,128)$ and then set the added bits to $d[0,128) + u[0,128)$, so a proof that holds for every fixed value of $d[0,128)$ covers both. It must charge for guessing the offset, which removes the masks: a term of order $q/2^{128}$ for $q$ classical queries to $H_5$, and at best $q^2/2^{128}$ for quantum ones. The second form takes no randomness beyond the pad, so it also suits deterministic signing, if the signer still derives its seeds from $k$.

[`pitfalls.py`](../scripts/faest/pitfalls.py) runs each form in 120 trials, with $X$ next in the witness. The signatures verify, and neither $X$ nor $k$ opens the gates. They grow by 176 bytes with the small parameters and 272 with the fast ones in the first form, and by 160 and 256 in the second, without its zeros. Both forms lie outside the theorems of note 000006, which read the key from this offset.

## Consequences for the proof

In the proof of Theorem 10.42, game $G_9$ swaps $d$ for a uniform string and claims the change is perfectly indistinguishable. The vole-mole project states the gap in this step, bounds its cost by the number of queries to $H_5$ times the probability of predicting $k$ from the public key, and names its counterpart in Theorem 10.53 (pull request 57). Section 10.2 of [note 000006's proof paper](../../000006-faest/faest-v3-security/paper.pdf) treats both readings of the step that [Chapter 17](../17-faest-pitfalls.md#the-gap-in-the-proof-and-its-repair) sketches. If $d$ is independent of $u$, decrypting the gates with $k$ succeeds only with probability about $2^{-128}$ (its Proposition 10.1). [`pitfalls.py`](../scripts/faest/pitfalls.py) runs this test on real signatures, with the true $d$ and with a random one.

Decrypting is slower than checking a guess against the public key, so it gives no attack. Section 10 of that paper fixes this step, its item I1, along with three others:

| Item | Step of the specification | Effect of the repair on the bound |
|--|------|------|
| I1 | The hidden labels, in Theorems 10.42 and 10.53 and their corollaries | Essentially none classically. The quantum term for an attacker who sees only the public key grows by a factor of at most 262 (Lemma 7.6 of the paper). |
| I2 | The ideal game of Lemmas 10.24 and 10.51 | None |
| I3 | Quantum soundness, Lemmas 10.48 and 10.49 | None |
| I4 | The ways in which a forgery can reach a programmed point, in Theorem 10.53 | Two small terms are added |

I5, I6 and I11, three smaller completions, are also needed; none affects the bounds. The rest of the section evaluates the printed bounds or remarks on definitions, scope and margins. These repairs alter no entry for the specification's theorems in [Appendix J](j-measurements.md#security-bounds) ([`bounds.py`](../scripts/bounds/bounds.py)). The factor in I1 shows only for keys that make few signatures. After one FAEST-128s signature it costs 2.9 bits at that appendix's prices for advantages, and 4.0 at those of the paper's Table 7.

---

[Contents](../README.md#contents)
