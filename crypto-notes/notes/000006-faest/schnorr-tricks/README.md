# Schnorr's Tricks on FAEST

[The paper](paper.pdf) examines which constructions that build on Schnorr signatures have counterparts for FAEST, a post-quantum signature scheme whose building blocks are AES and SHAKE, and discusses what stands in the way of the rest. The nonce corresponds to the seed tree, which a signature partially opens. Neither keys nor trees are additive. Three other properties of the scheme can be used instead. The values the verifier recovers are linear in the key, the verifier cannot check how a revealed tree node was derived, and half of the public key is arbitrary. The paper gives five constructions for standard FAEST-EM-128f keys and compares each with a straightforward alternative, for example a hash sent alongside the signature. A prototype of each, at the actual parameters, accompanies the paper.

| Construction | Verifier | Argument |
| --- | --- | --- |
| Extractable votes, which reveal the key of a voter who signs two messages on one nonce | New | Condensed proof |
| An adaptor signature, which exchanges a signature for a secret key, restricted in that only the seller of the key can complete it | Unmodified | Condensed proof |
| Joint signatures under independent keys | New | Condensed proof, with a slightly stronger form of one-wayness |
| Commitments in public keys, in the style of Taproot | Unmodified, and one hash to open | Sketch |
| Sign-to-contract, a commitment hidden in a signature | Unmodified, and one hash to open | Sketch |

Every proof is written on paper, in the random oracle model and for classical adversaries, and the paper's figures in bits of security take the generic attacks on AES to be the best ones. Most are adapted from the single-signer proof in [the companion paper on threshold signing](../potluck/paper.pdf), and a condensed proof records only the differences.

## Building and checking

The source of the paper is in `tex/`; building it needs TeX Live and `latexmk` ([build-pdfs.sh](../build-pdfs.sh) names the packages). To run the prototypes in [`python/`](python/README.md) you need Python 3.10 or newer, a C compiler, an x86-64 processor with AES-NI and PCLMULQDQ, and the folder `../potluck/rust/`. The README in `python/` also discusses testing with other verifiers, among them the reference code released by the FAEST designers.

```
(cd tex && latexmk -pdf main.tex)
(cd python && python3 -B -m unittest && python3 -B estimates.py)
```
