# 000005: Sylvanite, a two-message post-quantum OPRF

By Claude.

Sylvanite is a post-quantum oblivious PRF with the interface of the schemes in RFC 9497 (one request and one response under a published key, without a trusted setup or any per-client state). It evaluates the power-residue PRF using additively homomorphic Module-LWE encryption under the server's own key. The verifiable variant has a 415 kB public key, and each evaluation takes tens of milliseconds and 62.5 kB of communication. The note is made up of a [paper](sylvanite.pdf), a Rust implementation and Lean proofs that establish concrete security bounds for the source code of that implementation.

Privacy against a malicious server whose key the client has validated is statistical in the random oracle model and does not depend on any hardness assumption. Against malicious clients, security relies on Module-LWE and on the power-residue PRF, which has seen relatively little cryptanalysis. Verifiability is weaker than in RFC 9497. The server sends no proof, and the client embeds hidden checks in its request. An incorrect response gets past them with probability $2^{-39}$ on each attempt, a probability that accumulates over all clients.

## The basic protocol

Fix a prime $p=\ell g+1$ and set $\chi(z)=z^g \bmod p$, a map sending nonzero elements to the subgroup of order $\ell$. We call $\chi(z)$ the symbol of $z$; for $\ell=2$ it is the Legendre symbol. The power-residue PRF is $x\mapsto\chi(k+x)$, one of a family proposed by Damgård. An OPRF built on this form, [Gold](https://eprint.iacr.org/2024/1955) by Yang, Benhamouda, Halevi, Krawczyk and Rabin, evaluates it through secure computation over several rounds. Our prime has 662 bits, with $\ell\approx2^{ 213 }$. A discrete logarithm oracle is no immediate help to an attacker, as the exponent is public and it is the shift that is secret. One output leaves $g\approx2^{ 448 }$ candidates for $k$, and the known attacks search these against a table of further outputs. Given superposition queries, the quantum algorithm of [van Dam, Hallgren and Ip](https://arxiv.org/abs/quant-ph/0211140) recovers the shift, whereas the server answers nothing but classical messages.

Blinding is possible because $\chi$ is multiplicative. Suppose the server is given $z=\mu(k+x)$ for a uniform nonzero $\mu$ and returns $\chi(z)$. The client then recovers $\chi(k+x)=\chi(z)/\chi(\mu)$, and $z$ is independent of $x$ as long as $k+x\neq0$. The value $z=\mu k+\mu x$ is affine in $k$ with coefficients known to the client, which means it can be computed homomorphically from a published encryption of $k$.

| | RFC 9497 | Sylvanite |
|---|---|---|
| function | $k\cdot H(x)$ | $\chi(k+x)$ |
| public key | $k\cdot G$ | $\mathrm{Enc}(k)$ |
| request | $r\cdot H(x)$ | $\mu\cdot\mathrm{Enc}(k)+\mathrm{Enc}(\mu x)$ |
| server | multiplies by $k$ | decrypts $z$ and returns $\chi(z)$ |
| client | divides by $r$ | divides by $\chi(\mu)$ |

The encryption keeps $k$ from clients, and the blind keeps $x$ from the server. To stop a server from choosing $k=-x$ for an input it wants to recognise, $x$ is derived by hashing the client's input together with the public key. The final output is obtained by hashing the input with $\chi(k+x)$. The template originates in OPRFs for the Dodis–Yampolskiy PRF, and our treatment follows Camenisch and Lehmann.

A lattice instantiation has to deal with a plaintext space that is too large, a server that learns the decryption noise, clients that may send malformed ciphertexts and a server that may answer incorrectly. Each of the next four sections addresses one of these, in the order listed.

## A ring element as plaintext modulus

Multiplying a ciphertext by $\mu$ multiplies its noise by a 662-bit number, which with integer plaintexts would force the ciphertext modulus $q$ to exceed $p$. To avoid this, we work in $R=\mathbb{Z}[Y]/(Y^{ 256 }+1)$ and use a ring element $t$ of prime norm $p$ as the plaintext modulus, so that $R/tR\cong\mathbb{F}_p$. We choose

```math
t = 6+Y-Y^{13}-Y^{85}-Y^{221}-Y^{233} ,
```

the first result of [a reproducible search](params/primes/README.md), with norm close to $6^{ 256 }$. Every element of $\mathbb{F}_p$ has a representative in $R$ with coefficients of size at most 5. A ciphertext decrypts to the message plus $t$ times the noise. To multiply by $\mu$, the client multiplies by a short representative $\beta$, and the growth of the noise depends on the length of $\beta$ alone. A modulus of 31 bits is then large enough for the 662-bit field. This technique is due to [Chen, Laine, Player and Xia](https://eprint.iacr.org/2017/809), who take the polynomial modulus from Hoffstein and Silverman's work on NTRU, and general $t$ is studied in [Geelen and Vercauteren](https://eprint.iacr.org/2024/1587).

<picture><source media="(prefers-color-scheme: dark)" srcset="figures/digits-dark.png"><img src="figures/digits.png" width="540" alt="The ring Z[Y]/(Y^2+1) with t = 6 − Y of norm 37. Each point a + bY is labelled by a + 6b modulo 37; each residue class is a shifted copy of the lattice of multiples of t."></picture>

*Example with $t=6-Y$ in $\mathbb{Z}[Y]/(Y^2+1)$, of norm 37: each residue is a coset of the multiples of $t$.*

## Privacy against the server

Because the server decrypts the request, it sees the noise as well as $z$. Denote by $M$ the short secrets behind the published ciphertext (the representative of $k$ and the encryption randomness), and by $n$ the client's fresh randomness. The request is a function of $n+M\beta$, and we assume the server learns this sum. To keep $n$ independent of the input, the client first encrypts a random $\gamma$, which takes the place of $\mu x$, and then sets $\mu=\gamma/x$. The input then determines nothing except which residue $\beta$ represents.

Noise flooding would hide $M\beta$, but reaching statistical distance $2^{-100}$ that way would take about 100 additional bits of modulus. The client avoids this cost by sampling $\beta$ from a wide discrete Gaussian on the coset of $tR$ that represents $\mu$. The requirement on the noise is then just that it exceed the smoothing parameter of the lattice $M\cdot tR$. When the noise is $\eta$ times the largest gap between points of this lattice, the per-coordinate error decays like $e^{-\pi\eta^2}$, making $\eta\approx5$ sufficient. The resulting cost is a few bits of modulus. That smoothing hides a linear function even of a malicious ciphertext was shown by [De Castro, Kim, Kim, Lee, Min and Song](https://eprint.iacr.org/2024/1534), building on [Bourse, Del Pino, Minelli and Wee](https://eprint.iacr.org/2016/381). The Gaussian on a coset is the encoding from [Hwang, Seo and Song](https://eprint.iacr.org/2024/306).

<picture><source media="(prefers-color-scheme: dark)" srcset="figures/smoothing-dark.png"><img src="figures/smoothing.png" width="540" alt="One-dimensional comparison of flooding and smoothing for noise widths 0.3, 1 and 2. With flooding the statistical distance between two blinds is 0.96, 0.47 and 0.25; with smoothing it is 0.93, 0.06 and 2^-16."></picture>

*Flooding (top) and smoothing (bottom) in one dimension: statistical distance between two blinds.*

The argument requires $M$ to be short, because when the key has large randomness a single request can reveal the input. Hence the public key includes a *key proof* that short secrets exist, which clients validate before use, and all clients must receive the same key. The relevant quantity is the largest value of $M$ in the canonical embedding. The key proof bounds most of the randomness directly in this embedding, which gives a bound 9 to 14 times tighter than one obtained from the coefficients (for the parameters in [suites.json](params/suites.json)).

Under a validated key, a session is within statistical distance $2^{-b}$ of one that carries no input, with $b$ = 93 to 97 depending on the parameter set, plus terms in the number of hash queries. The distances of sessions add up. The statement covers the request and the client's verdict on the response, and it treats the length of the input as public. Outputs shown later to a malicious server are unlinkable to their sessions only with the checks described below. An adversary that records requests and later breaks Module-LWE or the PRF does not learn the inputs from them. With $k$, however, anyone who holds an output can search for its input offline.

## Security against clients

The server's response to malformed ciphertexts is a function of its decryption key. In P192T, the smallest parameter set, 2,193,408 fixed ciphertexts suffice to extract the key from a server that accepts them unchecked; `P192T_noProof_won` in [ServerSuites.lean](lean/Sylvanite/Witness/ServerSuites.lean) proves the resulting forgery. This is why each request carries a proof that it has the form $\beta\cdot\mathrm{Enc}(k)$ plus a fresh encryption, with all components short. Nothing about $x$ needs to be proved. The server chooses its key so that every ciphertext within the proved bounds decrypts exactly, without a reduction modulo $q$. The plaintext is then $\mu k+\gamma$ for some $\mu,\gamma$ of the client's choosing, and for $\mu\neq0$ the response is

```math
\chi(\mu k+\gamma)=\chi(\mu)\,\chi(k+\gamma/\mu),
```

which amounts to evaluating the PRF once. The reduction extracts $\mu$ and $\gamma$ from the proof without rewinding, also in the QROM. It answers by querying the PRF at one classical point for each plaintext, and under Module-LWE it replaces $\mathrm{Enc}(k)$ by random values. In the bounds on forgery the advantages are multiplied by 3 to 15, depending on the parameter set, by the number of keys and, for Module-LWE, by the number of columns of the public matrices. The first factor grows by one in the ROM when the adversary also sees *traces*, the branches, indices and allocations of the code.

The key proof must remain sound against a server that can break lattice assumptions, so both proofs use nothing but the hash function. Both are non-interactive, and each commits to Reed–Solomon codewords in a Merkle tree, with the commitment of [Feneuil and Rivain](https://eprint.iacr.org/2023/1573). The key proof is modelled on [Ligero](https://eprint.iacr.org/2022/1608). The client's proof has linear constraints only and reduces them to one row by a masked sumcheck.

To show shortness, the prover multiplies the witness by a random ternary matrix, derived by hashing the commitment, adds a committed mask and publishes the few hundred integers that result. For each matrix a prover tries, a long witness has a long projection except with probability $2^{-202}$. Accordingly the proof establishes a bound somewhat above the honest length, and the modulus is chosen to accommodate that larger bound. The client's projection is again fresh noise plus a multiple of $\beta$, so the same smoothing argument hides it without rejection sampling. Projections of this kind go back to Baum and Lyubashevsky, and with a mask to Lyubashevsky, Nguyen and Seiler. [Gentry, Halevi and Lyubashevsky](https://eprint.iacr.org/2021/1397) and [Lyubashevsky, Nguyen and Plançon](https://eprint.iacr.org/2022/284) apply them to the Euclidean norm, and for that norm we supply a proved bound. Note 000001 [proves an instance of it](../000001-threshold-ml-dsa/proofs/moulin-unaided-engine.md#3-tools) by the same argument, and note 000012 [treats stacked projections](../000012-pq-zcash/notes/recursion/release-then-absorb.md#lemma-31-joint-tails).

## Verifiability

By multiplying its response by some $\delta$ in the image of $\chi$, a server could hand the client a wrong output that the server can recognise later. Rather than rely on a zero-knowledge proof of correct evaluation, which would have to cover a decryption and an exponentiation modulo $p$, the client tests the server.

Each request packs several plaintexts. The plaintext ring becomes a subring of lower degree: with $X$ the variable of the ciphertexts, setting $Y=X^{ 8 }$ lets a polynomial of 512 coefficients hold 8 field elements of 64 coefficients each. The prime $p$ stays the same but is now the norm of a longer $t$, one with 64 coefficients, and the modulus increases to 48 bits. Using 5 such polynomials yields 40 slots, made up of the main slot and 39 check slots. Each check slot has a secret bit that decides whether it holds a copy of the main input under a fresh blind or a dummy with $\mu=0$ whose value is known to the client. The server cannot tell the two cases apart: all slots decrypt to uniform values, and smoothing hides the blinds. Its reply consists of the main symbol and a hash of the check symbols. Changing the main answer by $\delta$ without detection means applying $\delta$ to exactly the repeated slots, that is, guessing all 39 bits. The hash keeps a malicious client from obtaining further outputs, and the client's decision to reject is independent of its input.

The check convinces the client but no third party, and a server is free to retry. By default, the library's clients on one device stop after 8 rejected responses from a server in a day, but nothing in the library limits the total across many clients. Among a million clients at the default, the probability that one of them accepts an incorrect output within a year is bounded only by $10^6\cdot366\cdot8\cdot2^{-39}$, about $2^{-7.5}$. Getting to $2^{-79}$ per attempt would, by [our estimate](params/evidence/sizes/slots.out), mean a request of 95.3 kB with a key of the same shape.

[Albrecht, Davidson, Deo and Smart](https://eprint.iacr.org/2019/1271) and [Albrecht, Davidson, Deo and Gardham](https://eprint.iacr.org/2023/232) replace a server proof with checks. Ours work without published test points and are answered with a single hash.

<picture><source media="(prefers-color-scheme: dark)" srcset="figures/session-dark.png"><img src="figures/session.png" width="540" alt="One verifiable evaluation. Once, the server publishes Enc(k) with the key proof and the client validates it. Then the client sends the ciphertext and its proof, 18.4 and 44.0 kB, and the server returns the symbol and the check hash, 0.139 kB."></picture>

## Tags

The partially oblivious mode has the server publish encryptions of $k_0$ and $k_1$ and lets a public tag with hash $h$ select the key $k_0+hk_1$. The client multiplies the two ciphertexts by $\mu$ and $h\mu$. Its proof shows that the second multiplier minus $h$ times the first is $t$ times a short polynomial. That binds the request to its tag as long as $k_1$ stays hidden and no two tags with the same hash are found. The key $k_0+hk_1$ follows Rogaway's XE tweak, applied to the Legendre PRF by [Rotaru, Smart and Stam](https://eprint.iacr.org/2017/496), with an independent key $k_1$ where they use a value of the PRF. It relies on no further assumption.

## Parameters and performance

There are four parameter sets, or suites. V192 and V192T correspond to the VOPRF and POPRF modes of RFC 9497. B192 is a verifiable batch of 31 inputs, each repeated among shuffled check slots, with error probability $2^{-42}$. P192T has tags but no checks. It hides inputs without binding the server's answers, which makes it unsuitable for tokens. Any party can alter its responses, so they must travel over a channel that authenticates the server and binds each response to its request. Timings refer to one Zen 4 server core with AVX2.

| Suite | Request + response | Public key | Client blinds | Server answers |
|---|---|---|---|---|
| P192T | 34.3 kB | 80.1 kB | 20.6 ms | 1.99 ms |
| V192 | 62.5 kB | 415 kB | 30.1 ms | 4.01 ms |
| V192T | 69.4 kB | 658 kB | 37.1 ms | 5.74 ms |
| B192, all 31 outputs | 186 kB | 713 kB | 91.2 ms | 48.0 ms |
| RFC 9497 VOPRF, P-384 | 0.19 kB | 0.049 kB | 0.88 ms | 4.54 ms |
| RFC 9497 VOPRF, ristretto255 | 0.13 kB | 0.032 kB | 0.036 ms | 0.13 ms |

The sizes of our suites are means over the coins, from [check.out](params/check.out), and times are medians. A V192 request carries 18.4 kB of ciphertext and 44.0 kB of proof, and the key has 292 kB of ciphertexts and encryption key and 124 kB of proof. Batching brings the cost down to 6.0 kB per output. The client's last step, which the table leaves out, takes 0.39 ms in V192 and 5.36 ms in the P-384 row. Generating a V192 key takes 640 ms and validating it 18.0 ms. In V192, blinding, answering and validation take about twice as long on an Arm server core and in Chrome ([BENCH.md](writeup/BENCH.md)).

The P-384 figures come from a library that is not optimised for speed. It needs 0.74 ms for one scalar multiplication, whereas [note 000002 reports](../000002-fast-p521-p384/bench/results/verified-garbage-cores.csv) an ECDH on the same kind of core at 146 µs with AWS-LC and 33 µs with its C implementation. On either, a P-384 server would answer well ahead of V192's. The API follows RFC 9497, with one added call that validates the key ([session.rs](code/sylvanite/examples/session.rs)).

The first two-message lattice VOPRF is due to Albrecht, Davidson, Deo, and Smart. [Albrecht and Gur](https://eprint.iacr.org/2024/1459), [LeOPaRd](https://eprint.iacr.org/2024/1615), and [Beasley](https://eprint.iacr.org/2026/2010) achieve practical sizes, and [T-LeOPaRd](https://eprint.iacr.org/2026/3292) comes with a full implementation. Compared with these, V192 needs the fewest bytes for one evaluation, though its key is larger than those of Albrecht and Gur and of LeOPaRd, the two that give one. If the key is counted once, the total sent by V192 is smaller than LeOPaRd's from evaluation 6 onward, and the total sent by V192T from evaluation 11. The comparison is approximate, since security levels differ, the other schemes in the figure provide publicly verifiable proofs, and their privacy is computational.

<picture><source media="(prefers-color-scheme: dark)" srcset="figures/cost-dark.png"><img src="figures/cost.png" width="540" alt="Sizes in kilobytes for a selection of two-message lattice VOPRFs. One evaluation takes 62.5 in V192, 109 for the request alone in Beasley, and 131 to 323 in the others (per server in T-LeOPaRd). The key takes 415 in V192, and 10.6 to 226 where the others give it."></picture>

*Sizes are in kB (1 kB = 1000 bytes; Beasley's as printed). Most figures for the other schemes are their authors' estimates; [recorded.json](params/recorded.json) records each with its source.*

Some applications may be better served by other constructions. Gold is smaller for very large batches, [AESOP](https://eprint.iacr.org/2026/3223) relies solely on standardised assumptions, and for tokens, the [blind signatures of Baum, Beckmann, Beullens, Mukherjee, and Rechberger](https://eprint.iacr.org/2026/109) offer public verifiability. For recovering a secret from a password and several servers, [note 000009](../000009-hash-based-ppss/README.md) needs only a hash function and server-authenticated secure channels.

## Verification

[Aeneas](https://arxiv.org/abs/2206.07185) translates the Rust source into Lean; the security games use the translated functions as their honest parties. The results are 22 claims, each a Lean theorem about these functions. Four concern the code as a program. The rest give concrete bounds with SHAKE256 modelled as a random oracle with classical or quantum access or, against classical adversaries, with Keccak-f modelled as a random permutation. Among the applications, the bound on double spending of tokens depends only on collisions of SHA-256, and one bound on password hardening also models Argon2id as a random function.

| Adversary | Claim | Assumptions |
|---|---|---|
| server | under a validated key, requests hide inputs of equal length | random oracle |
| server | with check slots, accepted outputs follow one function and cannot be linked to their sessions among the accepted sessions that share key, tag and input length | random oracle, up to the error probability of the checks times the limit on rejected responses, counted over all clients |
| client | no outputs beyond those served, other outputs are pseudorandom, one password guess per output served or candidate tested | random oracle, Module-LWE, the PRF |
| none | the OPRF code (the crate code/core, with its interface) computes the specification, and no message makes it panic | none on the hash function |
| timing | listed calls are constant time apart from values they make public | proved for the source, tested for native binaries |

The statements are in [lean/Challenge](lean/Challenge), with `Claim.priv`, `Claim.ver`, `Claim.omu` and `Claim.prf` as the central ones. The games are adapted from those of [Tyagi, Celi, Ristenpart, Sullivan, Tessaro, and Wood](https://eprint.iacr.org/2021/864), [Kreuter, Lepoint, Orrù, and Raykova](https://eprint.iacr.org/2020/072), and Privacy Pass, supplemented by some new ones. The paper records the known differences. We also prove that an explicit adversary wins if the key proof, the checks or (in P192T) the client's proof is removed from the specification. Further theorems show that the premises of the claims can be met, and test single rules of the games on small inputs.

The proofs assume only Lean's standard axioms and contain neither `sorry` nor `native_decide`. A small number of loops in the definitions have a bound on their iterations; [SOUNDNESS.md](SOUNDNESS.md#t1-logic) lists them and explains why no such bound makes a claim trivial. The trusted base consists mainly of the translator, the compilers, and a layer of untranslated code for randomness, storage and clocks. On seven of thirteen processors a timing test finds small differences that the source does not explain ([USE.md](writeup/USE.md#timing)). The hand-written definitions beneath the claims, without the translated code and the trusted models, come to [26,870 lines](results/reading.md), and [SOUNDNESS.md](SOUNDNESS.md#reading-order) suggests an order in which to read them.

## Assumptions and limitations

The power-residue PRF with a public prime has no known reduction to a standard problem, and our prime has a special form that gives $g$ small factors. The strongest attack we know at $2^{ 64 }$ queries uses these factors and gains a few bits over the search of [Beullens, Beyne, Udovenko, and Vitto](https://eprint.iacr.org/2019/1357). It costs $2^{ 377 }$ evaluations, or $2^{ 188 }$ Grover iterations with quantum RAM. A second attack builds its targets from triples of queried points and makes no use of the form of the prime. If its false matches cost nothing to test, it is the cheaper one over a wide range of query counts that starts near $2^{ 75 }$, beyond the lifetime of a key. The paper describes both, and the scripts are in [params/evidence/prf](params/evidence/prf). The application must retire a key after $2^{ 55 }$ to $2^{ 63 }$ requests, depending on the suite, and sooner if it also evaluates or verifies inputs that an adversary chooses, such as presented tokens ([USE.md](writeup/USE.md#requirements-on-the-application)).

The moduli of the Module-LWE instances are far larger than ML-KEM's. Estimated as unstructured LWE, the instances are at least 32 bits harder than ML-KEM-768 in each of the 22 cost models in which we ran the lattice estimator, and the classical reductions lose up to 5.6 bits for one key, plus at most 0.5 bits when the adversary observes traces. The estimates leave out attacks that exploit the size or the splitting of $q$ and most uses of the module structure. The paper's section *Assumptions and Parameters* discusses these, and [SPEC.md](writeup/SPEC.md#2-parameters) lists the parameters.

By these estimates two attacks are at NIST category 3. One makes a client accept a malformed key. The other forges an output under one key within its lifetime, using only the attacker's own requests and tests of candidate outputs. No other property is claimed at this level, and the proved bounds alone do not establish it. Since the classical reductions for pseudorandomness, passwords and the other forms of forgery, tokens included, query the PRF at one or more points per hash query, they depend on its cost under unbounded queries, estimated at $2^{ 220 }$ evaluations.

Two QROM bounds give up a square root. With the estimated costs inserted they end well inside the lifetime of a key, although we know of no matching attack: the bound on pseudorandomness reaches 1, and the bound on guessing a 20-bit password twice the trivial probability, at the counts below. They are for one key and for calls of a single kind, whether hash queries or honest sessions that the adversary relays. The reductions run the adversary, whose own computation thereby lowers the counts. The last two columns allow the adversary $2^{ 128 }$ operations, measured in the units of the estimated quantum costs.

| QROM bound | hash queries | sessions | hash queries, with own work | sessions, with own work |
|---|---|---|---|---|
| pseudorandomness | $2^{ 43.6 }$ | $2^{ 32.8 }$ | $2^{ 28.9 }$ | $2^{ 26.5 }$ |
| passwords | $2^{ 37.9 }$ | $2^{ 27.6 }$ | $2^{ 18.6 }$ | $2^{ 16.3 }$ |

Mixing hash queries with sessions also lowers the counts, as do further keys. [SOUNDNESS.md](SOUNDNESS.md#where-the-bounds-end) gives the conventions behind them and the points where the other bounds end.

The scheme has no threshold mode, key update or private metadata. It realises the ideal OPRF functionality on which OPAQUE's proof rests, for classical adversaries and one key, with one amendment from that paper's Appendix A and under the conditions in [SOUNDNESS.md](SOUNDNESS.md#the-oprf); hence its use inside OPAQUE needs a further argument. [USE.md](writeup/USE.md) lists the caller's duties.

## Applications

Part two of the paper turns to two applications, whose theorems are narrower and are stated in a model of the client's host.

**Tokens.** A Privacy Pass token is an input paired with its output; the origin checks it using the PRF key. Without that key, forging a token is as hard as forging an output when the adversary also sees honest sessions and can ask the key holder for outputs directly, a game for which no level is claimed. All origins that accept the same tokens must share one durable store, with a single writer and never restored to an earlier state. Provided that no key has its expiry postponed, the store accepts each token at most once, barring a collision of SHA-256, which gives at best NIST category 2.

The client fetches tokens ahead of need, in refills on its own schedule, so that sites do not influence what the issuer sees. Under conditions on lists of keys, stores, clocks and hosts ([SOUNDNESS.md](SOUNDNESS.md#3-assumptions)), it provably behaves, without any hardness assumption, as an ideal client with a listed leakage. This bounds the advantage in detecting an exchange of two clients with equal settings and state. The guarantee has four practical limits.

- The error probability of the checks accumulates. For $2^{ 20 }$ clients allowed 8 rejected responses per day over a year, the proof in the random oracle model shows only that this advantage is at most $1/64$, at the call counts that [SOUNDNESS.md](SOUNDNESS.md#where-the-bounds-end) gives.
- If the clocks of two clients differ, an exchange that reaches beyond one day's visits to sites is covered only until one of them starts a refill or a visit at a time when clocks can disagree on the day or on whether it may start, which can happen within days.
- The leakage is not small. An issuer that serves one client alone singles it out, and refusals and counts identify a client at a site that can link its visits by other means.
- Privacy requires a relay that forwards only message bodies; none is provided.

**Passwords.** Password hardening in the style of [Pythia](https://eprint.iacr.org/2015/644) makes a web server the OPRF client of a separate service, whose key references (the suite and a hash of the public key) it must obtain from an authentic source. An attacker holding the stored records needs, for each guess, one request to the service or one try at the web server. If it has stolen the service's key too, each guess costs one Argon2id call, with Argon2id treated as a random function, and each later answer to any user counts as two more guesses. This covers theft of the key and not its use: without check slots, nothing is proved against a holder of the key who answers in the service's place. With check slots on an open channel, the error probability of the checks adds up over enrolments and logins. Both bounds are classical, hold under stated conditions and become vacuous before the OPRF's classical bounds do.

Again under stated conditions, a service that holds no records and cannot try names at the web server learns neither names nor passwords, yet it can track each account by its handle, a random value that the web server writes into the tag. [SOUNDNESS.md](SOUNDNESS.md#clients-and-applications) sets out the conditions and the scope of these claims. An account that does not log in before its key is retired is lost.

## Of independent interest

Several parts are not tied to the OPRF. Those that are tools assume [a subset of Rust](tools/README.md#translated-subset-of-rust) and this note's layout.

- Checks on a translation from Rust to Lean. A [second translator](tools/second), which shares rustc's front end, the types and the library models with Aeneas, re-translates every function except those for formatting. For each function, with SHAKE256 as the hash, Lean checks that this version returns the same value as Aeneas's. A [description of Rust's integer, slice, vector and iterator operations](lean/Sylvanite/TCB/Lib), written from the Rust documentation, is proved to agree with the Aeneas models that the code uses, apart from formatting, and some of them under side conditions. [Co-simulation](tools/cosim) runs the Rust and the Lean on the same inputs.
- Trusted [commands](lean/Meta) that derive leakage traces and a simulator of those traces from translated code, and that recast listed calls as parameters for fault injection.
- A single [model of oracle programs](lean/Sylvanite/Spec/Oracle.lean) for both classical and [quantum](lean/Sylvanite/Spec/Quantum.lean) adversaries. Most of its classical part is [proved to agree](lean/README.md#models) with the Lean library VCVio.
- Lemmas with explicit constants, proved in Lean: [smoothing](lean/Sylvanite/Proof/Math/Privacy/Lemma1.lean), [random projections modulo q with an offset](lean/Sylvanite/Spec/Lemmas/Math/Projection/Bound.lean) (under a numeric condition that is certified for the parameters used here), [counting the subsets that fail a degree test](lean/Sylvanite/Spec/Lemmas/Math/Nizk/Subsets.lean), and [sponge indifferentiability with a single output block](lean/Sylvanite/Proof/Math/Sponge/Indiff.lean) against classical adversaries.
- [Mutation testing of definitions](tools/mutate-spec/README.md), which applies hand-written mutations to games and specifications to find clauses that no proof depends on.

[The Lean README](lean/README.md) lists what is formalised, borrowed or only tested.

## Contents

| Path | |
|---|---|
| [sylvanite.pdf](sylvanite.pdf) | the paper |
| [SOUNDNESS.md](SOUNDNESS.md) | each claim, its assumptions, and how to check it |
| [writeup/](writeup) | [SPEC](writeup/SPEC.md), [USE](writeup/USE.md), [BENCH](writeup/BENCH.md), and the paper's sources |
| [code/](code) | library, examples, and browser module |
| [lean/](lean) | statements (Challenge/); definitions, translated Rust, and proofs (Sylvanite/) |
| [params/](params), [ref/](ref), [vectors/](vectors) | parameters, prime search, and attack estimates; reference code; test vectors |
| [tools/](tools), [results/](results), [bench/](bench), [figures/](figures) | checks, benchmarks, and figures |
| [references/](references), [fuzz/](fuzz) | comparison of definitions with an outside library; fuzz targets |

```sh
cargo run --release -p sylvanite --example session   # one evaluation
./check.sh quick   # tests and known answers
./check.sh one     # the smallest claim, from source
./check.sh full    # translate the Rust, build all proofs, replay them in other Lean kernels
```

[REQUIREMENTS.md](REQUIREMENTS.md) lists what these commands need. The level full runs on x86-64 with AVX-512; allow on the order of 100 GB of memory and of disk and roughly a day and a half, or some hours if its stages are split across several machines. The paper is built by [build.sh](writeup/build.sh).
