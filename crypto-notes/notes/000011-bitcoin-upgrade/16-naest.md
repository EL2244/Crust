# 16. Watch-only and stealth addresses

Today a shop's web server can hand out fresh Bitcoin addresses without being given their secret keys. Keys for the elliptic-curve leaves of the [proposed output type](01-output.md#terms) can be derived in the same way, but each output also needs a SHRINCS key. The server cannot derive that one, because computing it takes the secrets at the start of its hash chains. As [onedigitmoney points out](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/64), such a *watch-only* wallet must reuse one SHRINCS key, like the wallet of [Chapter 4](04-backup.md), or be sent a pool of them. [SomberNight](https://delvingbitcoin.org/t/design-for-a-bitcoin-cryptography-upgrade/3338/81) finds the same obstacle for multisig wallets.

[NAEST](https://delvingbitcoin.org/t/3139/1), by nazirk and colleagues, builds watch-only keys on FAEST. A FAEST signature is a zero-knowledge proof about one AES call. Their idea is to prove several calls in a row, and keep the values between them hidden. The construction needs a new verifier, because standard FAEST keys face the same obstacle as SHRINCS's (Section 3.1 of note 000006's paper [*Schnorr's Tricks on FAEST*](../000006-faest/schnorr-tricks/paper.pdf)). We implement NAEST, and then give a variant that takes up two questions that they leave open: attacks on many wallets at once, and a security proof.

## How NAEST works

The signer has a secret key $k$, and uses it to encrypt a constant $x_0$ that all wallets share. The result is the *wallet value*:

$$X = \mathrm{AES}_k(x_0).$$

The signer gives $X$ to a *viewer*, such as the web server. To make an address, the viewer picks a fresh block and encrypts it with $X$ as the key. That block and its encryption are the *address key*, the public key of one output.

![The signer's secret key k gives the wallet value X by one AES call. The viewer, who knows X, makes any number of address keys by a second call. A signature proves one whole path from k to an address key, and reveals only the address key.](figures/naest.svg)

A signature proves both calls. The viewer could prove the second but not the first, so it cannot spend. The signature hides $X$, so outsiders cannot tell which address keys belong together. This is a form of *key blinding*, as studied by [Eaton, Stebila and Stracovsky](https://eprint.iacr.org/2021/963) and by [Balumuri, Eaton and Lamontagne](https://eprint.iacr.org/2024/945).

A second version adds *stealth addresses*. Here the owner publishes $X$, and payers make their own address keys. If $X$ were still the AES key, anyone could then recognize them. So NAEST makes $X$ the plaintext instead, under a fresh key $J$ that the payer sends privately to the recipient. The signature hides $J$ as well. A viewer can use this version too, deriving each $J$ from a seed. Eaton, Stebila and Stracovsky proposed such a second encryption to blind Picnic keys. Balumuri, Eaton and Lamontagne nest AES in the same way, in a scheme that they prove secure against quantum attackers.

With $J$ hidden and freely chosen, one 128-bit ciphertext is too short to pin down the owner: a forger could match its own values of $X$ against decryptions under many $J$, in $2^{64}$ work. Eaton, Stebila and Stracovsky note this attack in their Appendix C. So the address key has two, as the blinded keys of Balumuri, Eaton and Lamontagne do for the same reason. Here they are of $X$ and of $X$ plus a constant. That makes three calls in all.

## What it costs

The size estimates of NAEST's authors turn out to be exact. We also built versions on FAEST's smaller Even–Mansour (EM) form, an option that [conduition raised](https://delvingbitcoin.org/t/3139/2). With FAEST's fast parameters, we [measure](scripts/faest/measure.py) these, beside SHRINCS's row from [Chapter 15](15-faest.md#side-by-side):

| Scheme | Bytes | Sign (ms) | Verify (ms) |
|------|--:|--:|--:|
| Stateless SHRINCS | 5,777 | 81 | 0.16 |
| NAEST, two calls | 7,210 | 1.2 | 0.57 |
| NAEST, two calls, EM | 5,530 | 1.0 | 0.41 |
| NAEST, three calls | 8,570 | 1.5 | 0.66 |
| NAEST, three calls, EM | 7,570 | 1.4 | 0.55 |

With EM, then, watch-only addresses fit in a signature a little smaller than stateless SHRINCS's, and take about 2.5 times as long to verify as SHRINCS's worst case. The salt and the proof below are for three calls.

[Jonas Nick notes](https://delvingbitcoin.org/t/3139/4) two further costs. Address keys have no stateful mode, so they give up SHRINCS's 548-byte signatures. And to send $J$, a stealth payment must carry a key encapsulation, which Nick puts at about 1 kB. To keep the payment private, that encapsulation must hide its recipient.

## Slowing attacks on many wallets

Every wallet encrypts the same $x_0$. So, as the authors observe, an attacker can guess a key, encrypt $x_0$ once, and compare the result with every known $X$. Any key that gives a wallet's $X$ can spend. Against a million wallets, finding such a key takes $2^{107}$ guesses instead of $2^{127}$.

The usual cure is to give each wallet its own input, a *salt*. But a visible salt would link the wallet's addresses. And a hidden salt must be tied to the address key, or a viewer could pick any key and decrypt $X$ to get a salt that fits. Tying it costs another AES call.

Our first change puts the salt inside $X$, which is already hidden and already tied to the address key. A wallet tries keys and 20-bit salts until the output happens to begin with the salt:

$$X = \mathrm{AES}_k(\text{the first 20 bits of } X).$$

A guess now tests only the wallets with one salt. Among a million wallets, the most common salt has about nine, so the loss falls from 20 bits to about three. Our variant also fixes two bits of the key, for the sake of its security reduction, so the search takes $2^{122.5}$ guesses ([`variant.py`](scripts/naest/variant.py)). For an ideal cipher, we prove that no classical search is more than 0.1 bit faster.

The price is a million tries whenever a wallet is created or restored. That [takes](scripts/faest/keygen.c) 23 ms on our machine, and we estimate about a minute on a microcontroller.

## A commitment that allows a reduction

The security reduction in FAEST's specification swaps the public key for a random look-alike, often one with no secret key. A forgery would then prove a false statement, which the proof system rules out. Look-alikes with a secret key are ordinary public keys, and a counting argument covers them.

Try this on the three-call NAEST, by swapping $X$. A constant fraction of address keys can still be signed for in principle, because by accident some other $X$ and $J$ give the same ciphertexts. The argument cannot exclude a forger who succeeds on just those keys.

Running such a forger would be a way to tell the accidents from the rest. Our second change makes that provably hard. [Bellebaum](https://eprint.iacr.org/2025/1193) blinds a key by committing to it, and signs by proving knowledge of the key pair and the opening. In the same way, we replace each of the address key's two ciphertexts with a commitment:

$$y = \mathrm{AES}_J(r) + h \cdot X.$$

The arithmetic is in $\mathrm{GF}(2^{128})$, and $r$ and $h$ are public. They and $J$ now come from hashing $X$ with a secret for that output, and the recipient must recompute all three, and each $y$ from them.

The reduction can now stage an accident. It picks a second $X$ and $J$, solves for the $h$ that makes both fit, and programs the hash to return it. That $h$ is built from an AES output under the second $J$, which the forger never sees, so it looks like any other. Staging makes accidents more common without the forger noticing, so its success cannot depend on them. It must also succeed on keys that nobody can sign for.

With both changes, our variant keeps the three-call version's features and signature sizes, and verifies within 5% of its time. Address keys grow from 32 bytes to 96. [Note 000012](../000012-pq-zcash/notes/signing/aes-proof-signature-quorums.md#unlinkable-addresses-from-a-watch-only-key) uses a commitment of the same kind for watch-only addresses under a signature from AES-256, of 9.0 or 9.6 kB.

We prove that neither a viewer nor a payer can forge, and that knowing $X$ does not link outputs whose secrets are uniform and stay hidden. The reduction extends [note 000006's proof](../000006-faest/README.md#security-proof) of FAEST to these three calls. It assumes random oracles, that AES is pseudorandom under many keys, and that the wallets' values $X$ are pseudorandom together. The last follows from the second, taken for keys with two bits fixed, but that route loses what the salt gains. The EM form also needs FAEST-EM's assumption on the commitments to its seeds, and a version of its other one, that the EM function is pseudorandom, for two calls on the same $J$.

As a heuristic, we give these assumptions the values that they have for an ideal cipher. After $2^{64}$ signatures these values put the bound on forgery at 117.6 bits for one wallet and 116.5 for a million, if no wallet's key leaks. With the assumption on $X$ derived from many-key security, the second figure is about 100.

The quantum figures are for $2^{40}$ randomized signatures, with no message signed twice under one key. Like note 000006, they assume that one field of a signature is hard to guess. Against a viewer of $2^{40}$ addresses whose secrets are fixed in advance, the bound gives 56.5 bits for a million wallets if a second AES block pins down a key, and 52.4 for one wallet without that assumption. The figures for FAEST itself are 57.4 and 54.7 ([`quantum.py`](scripts/naest/quantum.py)). Against a payer, or a viewer that chooses those secrets, the same proof needs a stronger form of one assumption, for which we can show only 44.6 bits.

[Appendix K](appendices/k-naest.md) has the construction, the exact statements and proofs, and a pitfall in adding per-account viewing keys to the two-call version.

One rule matters to anyone who implements either design: $k$ must come first among the secret inputs that a signature hides, as NAEST's authors write it. If a value that a viewer knows comes first, the viewer can recover $k$ from two signatures. [Chapter 17](17-faest-pitfalls.md) explains why. Our variant also needs randomized signing ([Appendix K](appendices/k-naest.md#construction)).

---

[Contents](README.md#contents) · Next: [Building on FAEST: two pitfalls and a repaired proof](17-faest-pitfalls.md)
