# Rime: specification

Rime is a threshold signing protocol for small groups, in which any $`T`$ of $`N`$ parties can sign and an unmodified ML-DSA verifier accepts the signatures. The main form of Rime for ML-DSA-65, in which the responses are sent under [masks](#8-a-signing-session) that cancel in the coordinator's sum, is specified here in two schedules. The first needs two rounds after the message, while the second needs three rounds but sends many fewer bytes. [The page on Rime](../ideas/test-split/rime.md) explains the design, [proofs/rime.md](../proofs/rime.md) contains the theorem, and [rime-variants.md](rime-variants.md) specifies the variants. Accompanying it are the [Lean statement](../lean/Rime/Statement.lean), the [crate](../code/rime/) and the [measured rows](../benchmarks/designs/rime.md).

*Words.* A *copy* is a cloned or reset party; the *host* is the machine or calling program that runs a party, with its store and all processes of the party, and each of its counts is one for all these processes ([Table C of the proof](../proofs/rime.md#9-inputs-under-copies-and-at-the-host)).

## 1. Overview

The $`N`$ parties carry the numbers 1 to $`N`$. Any $`T`$ of them can sign. Every message is routed through a coordinator, which holds no secret and is untrusted. The only secret a party stores is a 32-byte seed. This seed, together with public *recovery data* holding the group description, the public values and the certifications of all parties ([section 6](#6-recovery-data)), determines its share. None of the signing steps writes to storage. The host, however, keeps the group description, the party's number, the published identifier of the key, approvals with their uses, and counts in a store that must never be rolled back (section 10).

| Phase | Rounds | What happens |
|-|-|-|
| Key generation | 4, then a certification | The parties toss the matrix seed, deal short pieces of the key, open the pieces' images and sign the outcome. |
| Commit | 1, before the message | Each party draws $`K`$ nonces and sends their rounded images under a pad. |
| Reveal | 1 | Each signer sees the message, the signer set and the padded sum, and opens its pad. |
| Sign | 1 | Each signer computes the $`K`$ challenges, runs its own rejection test on each, and sends its accept bits with a masked response for each attempt that it accepts. |
| Respond | 1, in the second form alone | Sign sends the accept bits alone, and the coordinator then asks for at most four responses. |
| Combine | none | The coordinator adds the responses of an attempt that all accepted and forms the hint. |

Key generation and signing differ from FIPS 204, whereas public keys, signatures and verification conform to it. Each message is signed with its context string, in the pure mode of FIPS 204. HashML-DSA and an external $`\mu`$ are not defined here.

The checks a party is required to make are labelled (V1) to (V18) and (V23), and the proof cites them by these labels, while the variants use (V19) to (V22) and (V24) to (V27). If (V16) fails, the only effect is that a flag is left at 0. A request failing (V11) finds no state for its step and alters nothing. Failing any other check makes a party *abort*, which means it sends no further message of that run of key generation or [signing session](#8-a-signing-session) and erases the state. The checks must follow their printed order, with the tags of (V6) ahead of its digests, and lengths and (V23) ahead of [Accept](#9-the-accept-test-masks-and-the-sampler), the signer's own rejection test, though a check that depends only on the request and public data may come earlier. This ensures that no check or draw reads a value until the signature, mac, tag, digest or identifier covering it has passed. Any other order requires a single verdict for the step, given in a time that anyone can compute from public values. In suites 1 to 8, 11 and 12, a refusal under the printed order may reveal which check failed, provided that no comparison with an unsent value exits early ([proof](../proofs/order-of-tests.md#2-the-rule-and-the-theorem)).

## 2. Conventions

**Notation.** The symbols of ML-DSA are those of FIPS 204: $`q = 8380417`$, $`R_q = \mathbb{Z}_q[X]/(X^{256}+1)`$, $`(k, \ell) = (6, 5)`$, $`\eta = 4`$, $`\tau = 49`$, $`\beta = 196`$, $`\gamma_1 = 2^{19}`$, $`\gamma_2 = (q-1)/32`$, $`d = 13`$, $`\omega = 55`$. The first part of a *stacked vector* $`\bar{\mathbf{x}} = (\mathbf{x}, \mathbf{x}')`$ has $`\ell`$ polynomials, or 1,280 integer coefficients, and the second has $`k`$, or 1,536. The *image* of $`\bar{\mathbf{x}}`$ is $`\mathbf{A}\mathbf{x} + \mathbf{x}' \bmod q`$. A vector of polynomials is also read as the list of its coefficients, polynomial by polynomial, each from the constant term up. Products of polynomials are negacyclic and, unless a step says mod $`q`$, over the integers. The conjugate of $`c`$ is $`c^\ast(X) = c(X^{-1})`$. In pseudocode integers are exact, ^ is a power, juxtaposition multiplies, and //, >> and isqrt round down. The order of binding is that of Python: powers, a leading minus, then products, // and mod from the left, then sums, then shifts. Reduction mod $`m`$ returns a value from 0 to $`m-1`$. On bytes, x[a..b] is bytes $`a`$ to $`b-1`$, and all other ranges include both ends. A quoted name is its ASCII bytes, taken as one part. Lists indexed by parties are in increasing order of party number, and the *place* of $`i`$ in a list for $`S`$ is the rank of $`i`$ in $`S`$.

**Encodings.** All integers are little-endian. A decoder accepts only the one encoding and refuses every other length and string.

| Name | Meaning |
|-|-|
| le(x, m) | $`x`$ in $`m`$ bytes. A party's number and an attempt's index take 2 bytes. |
| a set of parties | the integer with bit $`i-1`$ set for party $`i`$, in 2 bytes. Lists of sets are in increasing order of this integer. |
| pack(v, m) | the entries of v mod $`2^m`$, $`m`$ bits each, first entry in the lowest bits; unused bits of the last byte are zero |
| pack_q(v) | pack(v, 23); the decoder refuses an entry of $`q`$ or more |

**Standard functions.** SHAKE256 (FIPS 202) and KMACXOF256 (NIST SP 800-185). From ML-DSA-65 (FIPS 204): ExpandA, CoeffFromHalfByte, SampleInBall, Power2Round, HighBits, UseHint, w1Encode, pkEncode, sigEncode and Verify. For the parties' *identity keys*, ML-DSA-87: KeyGen_internal from a seed, Verify, and Sign_internal with a given 32-byte rnd, applied to the string that Algorithm 2 of FIPS 204 forms from a context and a message. From ML-KEM-1024 (FIPS 203): KeyGen_internal, Encaps_internal, Decaps_internal and the check of an encapsulation key in its section 7.2.

**Hashing.** Each use of SHAKE256 outside the standards has its own 64-byte prefix, and each input part is preceded by its length. The output is 64 bytes unless a length is given. F is a keyed function whose inputs are a 32-byte key, a purpose byte, a counter and a 64-byte label; its output is 136 bytes. An implementation can keep the sponge state after the key, so that a call costs one permutation.

```text
framed(head, parts, size) = SHAKE256(head padded with zeros to 64 bytes || le(len(x), 8) || x for each part x), size bytes
HK(tag, parts, size = 64) = framed("rime/keygen/" || tag, parts, size)
H(tag, parts, size = 64)  = framed("rime/" || form || "/" || tag, parts, size)
F(key, purpose, counter, label) = KMACXOF256(key, le(purpose, 1) || le(counter, 4) || label, 136 bytes, "rime")
purposes: ID = 1, NONCE = 2, MASK = 3, TAG = 4, COIN = 5, PIECE = 7
pair(i, j) = 2^8 min(i, j) + 2^20 max(i, j)
```

The prefix of H names the form of the protocol. A *suite* is one byte of the group description; it selects the form and that form's table of parameters. This file defines suite 1 (form masked-65, two rounds after the message) and suite 2 (form flags-65, accept bits first). A party's identity key pair is ML-DSA-87.KeyGen_internal(HK("identity", [seed], 32)). In all forms but [clear Rime](rime-clear.md), which adds one, it signs under exactly three contexts: "rime/keygen/round", "rime/keygen/certify" and "rime/keygen/ack".

## 3. Parameters

Each pair $`(T, N)`$ has one row of Table 1. The two parts of a nonce have standard deviations $`\sigma_1`$ and $`\sigma_2`$, with $`\sigma_2^2 = V`$ and $`\sigma_1^2 = 32V`$. A session makes $`K`$ attempts, and a signer accepts an attempt with probability close to $`1/M`$. Two integers follow from $`(T, N)`$ and $`V`$:

```math
L = \mathrm{lcm}(1, \dots, \min(T, N-T+1)), \qquad Z = 64 L^2 V .
```

Column lnMZ holds the integer $`Z \ln M`$, which defines $`M`$. The columns nom, tilt, off and nb serve the key check (section 4), which bounds the length of a share times a challenge, and hid serves [steering](../terms.md#steering) (section 7), a public rule that adds a small offset to the nonce so that fewer hints are needed.

**Table 1.** Suites 1 and 2, which differ in $`K`$ alone. The last two columns are derived. The rows come from the programs in [code/calc/rime](../code/calc/rime).

| T of N | K, suite 1 | K, suite 2 | V/10^5 | hid | lnMZ/10^6 | nom/10^3 | tilt | −off | nb | L | M |
|-|-|-|-|-|-|-|-|-|-|-|-|
| 2 of 2 | 12 | 5 | 2228 | 21372 | 6652 | 18950 | 32 | 32711544669 | 5 | 1 | 1.594 |
| 2 of 3 | 14 | 6 | 2255 | 21498 | 30320 | 98850 | 32 | 31857919919 | 6 | 2 | 1.691 |
| 2 of 4 | 17 | 7 | 2282 | 21623 | 33810 | 118700 | 32 | 32546188428 | 7 | 2 | 1.784 |
| 2 of 5 | 18 | 8 | 2309 | 21748 | 36810 | 138400 | 32 | 32667521254 | 7 | 2 | 1.864 |
| 3 of 3 | 31 | 12 | 1612 | 22369 | 5749 | 18950 | 32 | 32810328916 | 5 | 1 | 1.746 |
| 3 of 4 | 48 | 18 | 1669 | 22748 | 29300 | 118700 | 32 | 32387274638 | 7 | 2 | 1.985 |
| 3 of 5 | 75 | 28 | 1707 | 22997 | 321900 | 1503000 | 30 | 30623116821 | 9 | 6 | 2.267 |
| 4 of 4 | 83 | 31 | 1280 | 23116 | 5206 | 19770 | 34 | 33694018438 | 5 | 1 | 1.888 |
| 4 of 5 | 213 | 78 | 1339 | 23621 | 29160 | 144200 | 32 | 31197568697 | 7 | 2 | 2.341 |
| 5 of 5 | 244 | 89 | 1072 | 23747 | 4839 | 19770 | 34 | 33711198307 | 5 | 1 | 2.024 |

## 4. Pieces, shares and the key check

**Pieces.** Each set $`U`$ of $`T-1`$ parties indexes a short stacked vector $`\mathbf{s}_U`$, a *piece*, with image $`\mathbf{t}_U`$. The parties outside $`U`$ *hold* the piece, and its *dealer* is the least of them. The key is $`\mathbf{s} = \sum_U \mathbf{s}_U`$, and $`\mathbf{t} = \sum_U \mathbf{t}_U \bmod q`$. A piece is distributed as an ML-DSA-65 secret key, with coefficients uniform in $`[-\eta, \eta]`$ for $`\eta = 4`$. It is expanded from a 32-byte seed and the label sid of the run.

```text
Piece(seed, sid, U):
1  key = H("piece/key", [seed, sid, U], 32);   label = H("piece", [sid, U, le(0, 1)])
2  for m = 0 to 10:
3      read F(key, PIECE, 4 m, label) || ... || F(key, PIECE, 4 m + 3, label) as 1,088 half-bytes, the low half of a byte first
4      polynomial m = the first 256 values that CoeffFromHalfByte accepts;  fail if there are fewer (probability under 2^-350)
Scale(x) = (x, 4 x')
```

**Shares.** Within a signer set $`S`$, the signers that hold a piece split it evenly. Party $`i \in S`$ has the share $`\mathbf{s}^{(i)} = \sum_{U \not\ni i} \mathbf{s}_U / \lvert S \setminus U \rvert`$, and the shares of $`S`$ sum to $`\mathbf{s}`$. Each $`\lvert S \setminus U \rvert`$ divides $`L`$, so a party computes with the integer vector

```math
\hat{\mathbf{s}}^{(i)} = \mathrm{Scale}\Big( \sum_{U \not\ni i} \frac{L}{\lvert S \setminus U \rvert}\, \mathbf{s}_U \Big) = \big( L\,\mathbf{s}_1^{(i)},\; 4L\,\mathbf{s}_2^{(i)} \big).
```

**Key check.** The check bounds the length of $`c\mathbf{s}^{(i)}`$, at the worst challenge and on average over challenges. The constant 112,896 = 48 · 2,352 of line 6 holds for every challenge, without the filter of section 7: the coefficients of $`cc^\ast`$ other than the constant one are at most 48 in size and their sizes sum to at most 49 · 48 = 2,352, so their squares sum to at most 112,896 ([its use](../proofs/rime.md#appendix-b-the-key-check-and-the-proof-of-lemma-9)). The square in that line needs no test of its sign, since the clause before it keeps mean under $`1.2 \cdot 2^{30}`$. The check runs in constant time, and only its result may be observable, behind the checks that cover the share ([proof](../proofs/order-of-tests.md#2-the-rule-and-the-theorem)). Here gram is the autocorrelation of the share; its coefficients 0 to 127 fix all the others.

```text
KeyCheck(x), for x = (p_1, ..., p_11):
1  if a coefficient of x lies outside [-2^nb, 2^nb): return false
2  gram = sum of p_l* p_l over l <= 5, plus twice the sum over l > 5
3  un[j] = gram[j] * (2^88 // nom) >> 48, for j = 0 to 127
4  mean = (49 un[0] >> 10) + 1
5  bound = LogMGF(tilt un[j] >> 10 for j = 1 to 127)
6  return bound did not fail, and off + tilt mean + bound <= 0,
          and (2 * 112896 * sum of un[j]^2 over j >= 1) >> 20 < (4 * 2^30 - mean)^2

LogMGF(a), for a = a[1..127]:
1  bound = 0
2  for i = 49 down to 2:
3      if some |a[j]| > 2^27: fail
4      g = a[1] X + ... + a[127] X^127;  g = g + g*;  sq = coefficients 0 to 127 of g g
5      cut = 2 isqrt(sq[0] // 255) CUT[i - 2] >> 8
6      e = (i - 1) cut + 2 * (sum of max(2 |a[j]| - cut, 0))
7      if e > 2^33: fail
8      sc = (2 Psi(e) (2^40 // (257 - i) + 1) >> 40) + 1
9      bound = bound + (i - 1) ((sc sq[0] >> 60) + 1)
10     a[j] = a[j] + (sc sq[j] >> 60), for j = 1 to 127
11 return bound

Psi(e):  x = (e e >> 30) + 1;  p = 2^31
         for j = 24 down to 1:  p = 2^30 + (((x p >> 30) + 1) (2^40 // ((2j + 1)(2j + 2)) + 1) >> 40) + 1
         return p

CUT = 738 681 645 619 597 580 564 551 539 528 518 508 500 491 484 476
      469 463 457 451 445 439 434 429 424 419 414 409 405 401 396 392
      388 384 380 377 373 369 366 362 359 356 352 349 346 343 340 337
```

## 5. Key generation

A *group description* is a version (1), the suite, $`T`$, $`N`$ and the length of a name, in one byte each, then the name and the $`N`$ identity keys in order (one option of section 8 adds a field). Its hash is pid = HK("description", [description]). The parties must agree on the description over a channel that they trust. Keys are delimited by length alone, so whoever assembles a description refuses a key of another length, and a name or list whose length does not fit its byte. It also refuses a [blank](definitions.md#blank-keys) key, and no signature verifies under one, so a blank place certifies nothing ([test](../code/rime/tests/blank.rs)). A party's number is the place of its key in the description, and no other list counts. A party that finds its place by search compares it with the number that its application expects before it acknowledges, approves a signer set or confirms a repair. Otherwise two corrupt parties that hand in a double key and an empty one move an honest party by one place, and in a suite with repair one honest repair then gives the key to $`T - 1`$ corrupt parties that include these two.<sup>[measured, 3 of 5](../code/experiments/attacks-rime/tests/double_key.rs)</sup>

A *run* is one party's execution of the rounds below. In each round every party sends an *entry*, and the coordinator returns the list of all entries. A *view* hashes the entries so far, without the signatures of round 2, with view_0 = pid and

```text
view_r = HK("view", [view_(r-1), le(r, 2), HK("entry", [entry_1]) || ... || HK("entry", [entry_N]), empty string]).
```

Every value that a run draws comes from one string of 32 fresh bytes. Draw reads the latest view at the time of its call.

```text
run = HK("run", [seed, pid, 32 fresh bytes])
Draw(name...) = HK("draw", [run, latest view, name...])
role = Draw("role"), at view_0
Deal(name, x = two zero bytes, size = 32) = H("dkg/draw", [role, name, x], size)
deal(i, l) = the seeds of the pieces U that i deals and l holds, in increasing order of U (empty if there is none)
KeyId(key, i, l) = F(key, ID, pair(i, l), H("id", [sid])), first 64 bytes
```

A piece from $`i`$ can reach only a party $`l \gt i`$, since the dealer is the least holder. Party $`i`$ runs these steps.

```text
Round 1 (commit to coins and deals)
 1  (V1) The description has version 1, a suite byte that a specification defines, and a row for T and N. It lists N distinct keys, with the own key at place i.
 2  coin = Deal("coin");  seed_U = Deal("seed", U) for each U that i deals
 3  entry = Draw("nonce")[0..32] || H("dkg/coin", [pid, i, coin]) || H("dkg/deal", [pid, i, l, deal(i, l)]) for l > i

At each of the four replies, before the next step; view_r is formed once the checks on reply r pass
 4  (V2) All lengths are exact, and the own entry (in round 2 with its signature) is unchanged.
         At reply 1, wherever deal(l, m) is empty, its digest is H("dkg/deal", [pid, l, m, empty string]).

Round 2 (open the coin, under a signature)
 5  (ek, dk) = ML-KEM.KeyGen_internal(d, z), for d || z = Draw("kem")
 6  entry = ek || coin
 7  sign HK("round", [view_1, le(2, 2), i, HK("entry", [entry])]) in the context round, with rnd = Draw("sig")[0..32]

Round 3 (deal the pieces, hide their images)
 8  (V3) The signature of each other party verifies.   (V4) Each ek is valid, and each coin opens its digest.
 9  (rho, sid) = H("dkg/rho", [view_1, coin_1 || ... || coin_N], 96), as 32 and 64 bytes;  A = ExpandA(rho)
10  for each l > i:
        (key, ct) = ML-KEM.Encaps_internal(ek_l, Draw("m", l, ek_l)[0..32])
        ps = HK("pair", [key, view_2, i, l, ct]);   x = deal(i, l) xor HK("pad", [ps], length of the deal)
        tag_l = HK("tag", [ps, x]);   kappa_il = H("dkg/pairkey", [HK("give", [ps])], 32)
        send ct || x to l as a private message, which lies outside the views
11  root = Deal("root");  kappa_i = H("root/key", [root])[0..32]
12  (V5) s_U = Piece(seed_U, sid, U) does not fail, for each U that i deals
13  if i deals a piece:  op = Deal("opening", view_2, 48);
        hidden = (64 zero bytes || pack_q(t_U) for each dealt U) xor H("dkg/image", [view_2, i, op], same length)
    else hidden and op are empty
14  entry = tag_l for l > i || KeyId(kappa_i, i, i) || KeyId(kappa_il, i, l) for l > i || hidden

Round 4 (open the images)
15  for each l < i: decapsulate ct, form ps = HK("pair", [key, view_2, l, i, ct]) and kappa_li as above
    (the sender comes first; kappa_il and kappa_li name this one key)
16  (V6) The tag listed by l for i is HK("tag", [ps, x]), and the unpadded deal has the digest of round 1.
17  entry = op (empty if i deals no piece)

Certification
18  (V7) Each dealer's string opens to 64 zero bytes and to images with entries below q.
19  public = rho || sid || for l = 1 to N the N - l + 1 key identifiers in the entry of l in round 3, in their order || pack_q(t_U) for all U
    gid = HK("group", [pid, view_4, HK("public", [public])])
20  secret = root || kappa_il for all l other than i, in order || seed_U for all held U
    mac = HK("mac", [seed, gid, i, secret]);   box = (secret xor HK("box", [seed, mac], same length)) || mac
21  open the box and run Load on it (section 6)
22  send box and a signature on HK("certify", [gid, i, box]) in the context certify, with rnd = Draw("sig")[0..32]
```

All lengths follow from the description, so a message is a plain concatenation. A party sends its entry, with its signature in round 2 and its private messages in round 3. A reply lists all entries (each with its signature in round 2), then the private messages for its receiver. A certification is the box and the signature. An abort shows no culprit, since the network can alter any unsigned message; the exception is (V4), where the failing entry is signed. In (V4) an ek is valid if it passes the check of FIPS 203 and is not [blank](definitions.md#blank-keys). A run takes each step once. It lives in memory only, and is never stored, copied or resumed.

In about one or two honest key generations in 100, one party's run ends at (V9).<sup>[measured](../code/calc/rime/keys.py)</sup> No recovery data result, and the parties start new runs on new fresh bytes. A run outputs no key. Rounds 3 and 4 are unsigned, so one party can certify a view that the others never saw. At 2 of 3 with no corrupt party, party 3 certifies a key under which the coordinator signs alone, and Check refuses it. With the locks of bound sessions (section 8), party 3 still certifies another view, of the true key.<sup>[measured](../code/calc/security/attacks-rime-runs.py)</sup> Agreement is shown only by all $`N`$ certifications together. The public key comes from Check (section 6), and key generation is complete for a party at its first Recover. The key is pkEncode($`\rho`$, $`\mathbf{t}_1`$) for $`(\mathbf{t}_1, \mathbf{t}_0)`$ = Power2Round($`\sum_U \mathbf{t}_U`$), and the whole of $`\mathbf{t}`$ is public.

## 6. Recovery data

The *recovery data* are the length of the description (4 bytes), the description, view_4, public and the $`N`$ certifications. They hold no secret in the clear, and anyone may store or supply them.

```text
Check(data):    (V10) the data decode, the description has version 1, a suite and a row as in (V1),
                the identity keys are distinct, and each party l validly signed
                HK("certify", [gid, l, box_l]), with gid computed as in step 19. Return pid, gid, pk and the public values.
Recover(seed, data):  abort unless the data hold the trusted description (section 5); run Check; find the place i of the own identity key, or abort;
                mac = the last 64 bytes of box_i;   secret = the rest xor HK("box", [seed, mac], same length);
                abort unless mac = HK("mac", [seed, gid, i, secret]);   Load.
Load(secret):   (V8) The identifiers of kappa_i and of each kappa_il match public, and each held piece,
                     drawn by Piece from its seed, has the image that public lists.
                (V9) For each signer set S that contains i, KeyCheck passes on the integer share of i in S.
                Return kappa_i, the pair keys and the pieces.
```

Recover is the only way to obtain a share, both the first time and after a loss, and any number of processes may run it. Anyone can change a box under its old mac, so Load runs only after Check and the mac, and (V9) only after (V8). In a test that placed (V9) ahead of Check and the mac and made its result observable, [a changed box](../proofs/order-of-tests.md#1-why-the-order-matters) gave one cheater the key at 2 of 3 in at most 62,000 calls. The cheater used pieces found by a search among up to $`2^{34.4}`$ seeds.<sup>[measured](../code/calc/security/rime-order-of-tests.py), on models of the search and the key check</sup> Check does not establish which group the data belong to, so a relying party compares pid with the description that it trusts. A relying party that tests neither pid nor gid accepts a stranger's key.<sup>[measured](../code/calc/variants/rime_copies_inputs.py)</sup> Several runs on one description can give several valid keys, and nothing retires one. With no published gid, a second, planted key passes at 3 of 4 from copies of both honest runs, and an approval filed by the group's name signs under the other key.<sup>measured ([planted key](../code/calc/variants/rime_copies_inputs.py), [filing](../code/calc/security/randomness-rime-disk.py))</sup> The group must therefore also publish which gid it uses, over a channel that parties and relying parties trust, and each of them compares it. A party may *acknowledge* a key, after it has stored the data and recovered from them, by signing gid in the context ack with 32 fresh bytes as rnd. A group publishes a gid and uses its key only when all $`N`$ acknowledgements exist, since a party without the data cannot sign. The *confirmed data* are the string "rime/record", the length of the recovery data (4 bytes), the recovery data and the $`N`$ acknowledgements. They are valid if Check accepts, pid is the expected one and each acknowledgement verifies. Validity alone does not select the key in use. The group stores the confirmed data, since a repair needs them and a party that has lost its seed cannot acknowledge again. Only [suites with keys from seeds](rime-variants.md#4-keys-from-seeds-and-repair) have a repair. In suites 1 and 2 a lost seed is a lost share. The key can no longer sign once $`N - T + 1`$ seeds are lost, which is one seed at $`N = T`$. The $`T - 1`$ seeds that remain then open 1 of 2 pieces at 2 of 2, 2 of 3 pieces at 2 of 3 and 9 of 10 pieces at 3 of 5, and do not sign.<sup>[measured](../code/calc/security/attacks-rime-runs.py)</sup>

## 7. From commitments to a challenge

Each signer computes Cell on the secret images of its own nonces; section 10 says how long the cells stay secret. Each signer also computes Open and Steer itself, from inputs that are public by then. The coordinator does so too, except in one case under wanted attempts (section 8), and it alone runs Combine.

**Opening the sum.** A signer commits to attempt $`j`$ by ten bits for each coefficient $`w`$ of its image. They name one of 1,024 cells of nearly equal size (8,177 to 8,185 values), so sums of cells wrap mod 1,024 as sums of coefficients wrap mod $`q`$. Signers send the cells plus a pad, and the coordinator adds these values. Once the pads are known, the *opened sum* $`\tilde{\mathbf{w}}_j`$ lies within $`4100\thinspace T`$ of the sum of the images in each coefficient.

```text
Cell(w) = (w + (w >> 10)) >> 13
Open(sum, pads) = ((2 x + T) q >> 11) mod q,   for x = (sum - sum of the pads) mod 1024
```

**Steering.** The summed noise is wider than in ML-DSA, and a signature carries at most 55 hints. Steering therefore adds to the nonce a small public *offset* $`\mathbf{u}`$, chosen among 4,096, that moves $`\tilde{\mathbf{w}}_j + \mathbf{A}\mathbf{u}`$ away from the edges of the 16 intervals of HighBits. It then tries the three coefficients nearest to an edge in either interval. This gives eight strings $`\mathbf{w}_1`$ and eight *challenge inputs* $`\mu \Vert \mathbf{w}_1`$. A challenge passes the *filter* if its autocorrelation is small. The *pick* is the best input whose challenge passes, and an attempt without one has no challenge.

```text
phase(x) = (2^16 x + q // 2) // q mod 2^16          coarse(v) = ((v + 8) >> 4) mod 256
excess(r, x) = max(r - |x|, 0)                      rot(v, e) = each polynomial of v times X^e, for 0 <= e < 512
Filter(c) = the squares of coefficients 1 to 127 of c c* sum to at most 2048

Steer(mu, w):
 1  r1 = (isqrt(hid^2 + 49 * 2^26 // 12) * 24 // 10 * 4096 + q // 2) // q
 2  A0, A1 = phase of columns 0 and 1 of A, in coefficient form
 3  for e = 0 to 4095:  score_e = sum over coefficients of
        excess(r1, (coarse(phase(w) + rot(A1, e // 512)) + coarse(rot(A0, e mod 512))) mod 256 - 128)^2
 4  e = the first index of least score;   u = (X^(e mod 512), X^(e // 512), 0, 0, 0)
 5  v = (phase(w) + rot(A1, e // 512) + rot(A0, e mod 512) + 2048) mod 2^16;   off = 8 (v mod 4096 - 2048)
 6  near = the three places of largest |off|, in falling order of |off|, the lower place first at a tie
 7  t0' = (2^19 t0 + q // 2) // q;   r2 = hid * 24 // 10 * 2^19 // q
 8  for choice = 0 to 7:
        m = zero vector;  for b = 0 to 2, if bit b of choice is set:  m[near[b]] = 1 if off[near[b]] >= 0, else -1
        w1 = ((v >> 12) + m) mod 16;   ctilde = SHAKE256(mu || w1Encode(w1)), 48 bytes;   c = SampleInBall(ctilde)
        x = (off - 32768 m + c t0' + 32768) mod 2^16 - 32768;   g = 16384 - |x|;   cost = (excess(r2, g) >> 2)^2
        score = sum of cost where g >= 0, plus sum of 2 (r2 >> 2)^2 - cost where g < 0
 9  return (u, w1, ctilde, c) for the first choice of least score with Filter(c), or no pick
```

An implementation may cap the streams of SampleInBall and ExpandA at lengths that fail with negligible probability. On a short draw it aborts, or it goes on as the crate and the Lean model do: a challenge with too few terms counts as failing Filter, and zeros fill a polynomial of the matrix. All parties use the same caps. Going on is safe, since the event follows from public values, no short challenge is picked, and the two ways differ on this event alone. Either way caps add one term to each bound, where Verify has no cap or refuses past its caps. For the crate's 256 bytes and 448 candidates it is under $`2^{-137}`$ at $`2^{128}`$ queries, also quantum ones in $`2^{64}`$ layers. Caps below the least bounds of FIPS 204, Appendix C (221 bytes, 298 candidates), would move the quantum bound.<sup>[proof](../proofs/rime-carried.md#2-caps-on-streams); [computed](../code/calc/security/rime-carried.py)</sup> The two scores estimate the number of hints. They affect how often an attempt combines, and the proof holds for any score that is a public function of its inputs and queries no further hash.

**Combining.** Given a pick and the sum $`\mathbf{z}`$ of the offset and the responses, the coordinator forms the hint directly.

```text
Combine(w1, ctilde, z):
1  c = SampleInBall(ctilde);   z = z mod q, centred;   r = A z - 2^13 c t1 mod q;   h = 1 where HighBits(r) differs from w1
2  if max |z| < 2^19 - 196, UseHint(h, r) = w1 and h has at most 55 ones: return sigEncode(ctilde, z, h)
3  else return nothing
```

## 8. A signing session

A party keeps each state of a session in memory under a *handle* hd. A state names its gid and its party. A step first takes, in one atomic act, the state that the step before it left under hd for this gid and party, and so uses it up whether or not a later check fails (V11). A request that finds no such state gets no answer and changes nothing. The lookup by handle, gid and party is the host's duty. A state is never stored, copied or resumed, and it may be dropped at any time. Table 2 gives the messages. The vector hi joins hi_0 to hi_(K-1); sum travels and is hashed as pack(sum, 10), and want travels as pack(want, 1). The transport names the gid at Offer.

**Table 2.** Messages of a session, with lengths in bytes.

| Step | Coordinator to party | Party to coordinator |
|-|-|-|
| Offer (at first use, or when no handle is left) | a request | hd (64) |
| Commit | hd, salt (64 + 32) | cm, sw, the next hd (128 + 1,920 K) |
| Reveal | hd, $`S`$, cm of each signer, sum, length of ctx, ctx, msg (67 + 64 T + 1,920 K, ctx, msg) | sd (48) |
| Sign | hd, sd of each signer (64 + 48 T) | flags ($`\lceil K/8 \rceil`$); in suite 1 also one response for each set flag (3,680 each) |
| Respond (suite 2) | hd, want (64 + $`\lceil K/8 \rceil`$) | at most four responses (3,680 each) |

```text
Offer:   hd = H("handle", [48 fresh bytes]);  keep hd;  send hd

Commit(hd, salt):
 1  tk = H("token", [gid, i, hd, salt])
 2  for j < K:  ybar_j = Sample(kappa_i, NONCE, H("nonce", [tk, j]), 32 V, V);  abort if a draw fails
 3              hi_j = Cell(image of ybar_j)
 4  sd = F(kappa_i, TAG, 2, tk)[0..48];   cm || pad = H("commit", [gid, i, sd], 64 + 1920 K), with pad read as 10-bit values
 5  sw = pack(hi + pad, 10);   keep tk, the nonces, sd and cm under hd;   make a new offer hd';   send cm, sw, hd'

Reveal(hd, S, cm_l for l in S, sum, ctx, msg):
 6  (V12) All lengths are exact, and S is a set of T parties among 1 to N that contains i.
 7  (V13) The list has the own cm at the place of i.
 8  (V14) The application approves (gid, S, ctx, msg).
 9  mu = SHAKE256(SHAKE256(pk, 64 bytes) || 0 || len(ctx) || ctx || msg, 64 bytes), as in FIPS 204
10  ssid = H("session", [gid, mu, S, the joined cm_l, sum]);   keep the state with mu, S, the list, sum and ssid under hd;   send sd

Sign(hd, sd_l for l in S):
11  (V15) For each l, H("commit", [gid, l, sd_l], 64 + 1920 K) begins with the kept cm_l. Its rest is pad_l.
12  for j < K:  pick_j = Steer(mu, part j of Open(the kept sum, pads));   abort if no attempt has a pick
13  lb = H("challenges", [ssid, ctilde_0 || ... || ctilde_(K-1)]), with 48 zero bytes where there is no pick
14  for j < K:  coins = F(kappa_i, COIN, m, H("coin", [tk, lb, j]))[0..8] for m < 64
15              (V16) flag_j = pick_j exists and Accept(c_j, shat, ybar_j, coins), for the integer share shat of i in S
16  for each j with flag_j = 1:
        z = y_j + c_j shat_1 L^(-1) + sum over l in S, l > i, of r_il - sum over l in S, l < i, of r_li   (mod q)
        where r_il = Mask(kappa_il, pair(i, l), H("mask", [lb, j]))
17  send pack(flags, 1) || pack_q(z) for each set flag
```

**Accept bits first (suite 2).** Most responses of suite 1 are never used: only one attempt is needed, and from $`T = 3`$ on most belong to attempts that another signer rejected. In suite 2, Sign stops after step 15, keeps its state under hd and sends the flags alone. One more step sends the responses that can be used. Sessions are also smaller, so about one in eight to one in twelve fails and is repeated: the chance is $`(1 - c/M^T)^K`$, for the rate $`c`$ at which an attempt that all signers accept combines.<sup>[computed](../code/calc/rime/rows.py)</sup>

```text
Respond(hd, want):
18  (V17) want has K bits, of which at most four are set.
19  for each j with want_j = 1 and flag_j = 1: form z as in step 16;   send pack_q(z) for these j, in order
```

Respond runs no accept test and needs no approval, so the kept flag alone guards a rejected attempt. Suppose step 19 omitted the condition flag_j = 1. The response to a rejected attempt would then have mean $`M/(M-1)`$ times $`c\,\mathbf{s}^{(i)}`$. In that case $`T - 1`$ corrupt signers obtain the key after $`2^{22.8}`$ to $`2^{24.0}`$ sessions, depending on the row. At 5 of 5 they obtain $`\mathbf{s}_1`$ and a forgery after $`2^{22.0}`$ sessions.<sup>[measured, scaled](../code/calc/security/attacks-rime-accept-bits.py)</sup> The coordinator asks for the first four attempts that all signers flagged.

**The coordinator** asks $`T`$ parties to commit, each with a fresh salt, and may do so before the message is known. It sets sum to the sum of their unpacked sw mod 1,024, and sends Reveal and then Sign. For each attempt $`j`$ that all signers flagged, it computes Combine on $`\mathbf{u}_j + \sum_l \mathbf{z}_{l,j}`$, in which the masks cancel. It outputs the first signature that ML-DSA.Verify accepts. If there is none, it starts a new session on new commitments. A handle serves one session. The coordinator can test lengths, ranges and the openings of cm, and can test that no flag is set on an attempt with no pick. It skips Sign if no attempt has a pick.

Messages of a session are unsigned. A failed test therefore blames a party only as far as the channel authenticates that party and ties each reply to its request, since a late reply from another session fails the same tests. Suppose the channel's tag covers the reply alone. Then a late reply to Reveal blames its honest sender in suites 1 and 2. A tag on step, request and reply turns it into silence.<sup>[measured](../code/calc/security/attacks-rime-blame.py)</sup> No theorem claims blame in this form. A signer names no co-signer. A seed that fails (V15) shows only that the coordinator's request is false, and in a bound session it does not show even that. Silence blames nobody, since anyone can use up a state. When a stranger sends the handle alone at Commit, Reveal or Sign, 0 of 3 sessions sign, against 3 of 3 when requesters are authenticated. At Respond the figures are 0 of 24 and 22 of 24.<sup>measured ([Commit to Sign](../code/calc/security/attacks-rime-blame.py), [Respond](../code/calc/security/attacks-rime-accept-bits.py))</sup> The coordinator cannot test a masked response. With Mask taken as a random function, two runs with different cheaters send equal bytes, and neither signs. The same holds in suite 2 (8 of 8).<sup>measured ([suite 1](../code/calc/security/attacks-rime-spoilers.py), [suite 2](../code/calc/security/attacks-rime-accept-bits.py))</sup> After a failed session, the coordinator should try another signer set.

**Options.** Bits of the suite byte fix three options for the life of a key. The form, the prefix of H and the row are those of the byte mod 32.

**Bound sessions.** A signer whose fresh bytes repeat, or whose state is copied, can be made to answer two challenges on one nonce, which gives the key to $`T - 1`$ corrupt co-signers. This option lets one sound co-signer prevent that, with no further round: beside it the signer meets new nonces, shut seeds or a refusal.<sup>measured ([sessions](../code/calc/security/randomness-rime-sessions.py), [bound](../code/calc/security/randomness-rime-bound.py))</sup> In suite 2 the seed of the sound signer stays shut (4 of 4) or the tag fails (8 of 8).<sup>[measured](../code/calc/security/randomness-rime-accept-bits.py)</sup> The option adds 128 to the suite byte and ties commitments to the signer set. A pad seed then opens, and Sign then passes, only when all honest signers have bound the same session. Let hds join the handles of all signers in $`S`$.

```text
Commit(hd, salt, S, hds):   (V12) on S, and hd stands at the place of i in hds.
                            fresh = the 48 bytes that give the next handle;   keep S and hds
                            tk = H("token", [gid, i, hd, salt, S, hds, fresh])
Reveal:                     (V12) also tests that S is the kept S.
                            ssid = H("session", [gid, mu, S, the joined cm_l, sum, hds])
                            tag_il || gate_il = F(kappa_il, TAG, i, ssid)[0..80], 32 and 48 bytes
                            tag_li || gate_li = F(kappa_il, TAG, l, ssid)[0..80]
                            send sd xor (gate_li over the other l in S), then tag_il || gate_il for each other l in S
Sign(hd, sd_l for l in S, tag_li for the other l in S):
                            after (V15):  (V18) each tag_li is the one that kappa_il gives, compared in constant time
```

The coordinator removes the gates from the replies to Reveal, and a failed opening then blames nobody. The option adds $`64T + 2`$ bytes to the Commit request, $`80(T-1)`$ to the Reveal reply and $`32(T-1)`$ to the Sign request.

The option gates key generation in the same way, so that a copy of a dealer cannot open its images on a side branch unless each party above it is corrupt or has a run that is copied or repeats its bytes. A dealer with no party above it has no lock. With ps_il the value ps of the pair with sender $`i`$, two steps change, and an entry of round 4 grows by 48 bytes for each dealer below its party.

```text
lock_il = HK("open", [ps_il, view_3], 48), for i < l
step 17   entry = op xor (lock_il over l > i), if i deals a piece, then lock_mi for each dealer m < i
step 18   (V7) reads op_m = the first 48 bytes of the entry of m xor (lock_ml as listed by each l > m)
```

**Fewer attempts.** This option adds 32 to the suite byte. The description then carries $`K`$ in 2 bytes after the length of the name, and (V1) tests that $`T \lt K \le`$ the row's $`K`$. Sessions are smaller and fail more often.

**Wanted attempts (suite 1).** This option adds 64 to the suite byte. It serves a coordinator co-located with one signer, and (V1) refuses it at $`T = 2`$ and with suite 2. The Sign request ends with pack(want, 1), and (V23) tests its length and unused bits. Steps 12 and 13 still read all $`K`$ picks. In step 15, flag_j also needs want_j = 1, and for an unwanted attempt the coins are not computed. The coordinator first gives the local signer Sign with all bits set, and sends its flags as want to the others. It ends the session if no flag is set, and refuses a flag on an unwanted attempt. It may take the picks from the local signer in place of steering itself, if they name this session and each flag has a pick. No round is added, and remote signers send about $`K/M^2`$ responses in place of $`K/M`$.

## 9. The accept test, masks and the sampler

**Accept.** For the shift $`\mathbf{v} = c\,\mathbf{s}^{(i)}`$ let $`\theta = \ln \big( \varphi_\Sigma(\bar{\mathbf{y}} + \mathbf{v}) / M \varphi_\Sigma(\bar{\mathbf{y}}) \big)`$, where $`\varphi_\Sigma`$ is the normal density with the nonce's variances. The integer e below equals $`-Z\theta`$, and the test accepts with probability $`\min(1, e^\theta)`$, less at most $`2^{-58}`$ ([proof](../proofs/rime.md#appendix-c-tests-samplers-and-tables)). It uses one 64-bit coin for each set bit of e.

```text
Accept(c, shat, ybar, coins):
1  W = c shat, over the integers, with parts W1 and W2
2  e = 2 L (<y, W1> + 8 <y', W2>) + |W1|^2 + 2 |W2|^2 + lnMZ
3  return e <= 0, or coins[m] < P[m] for every set bit m < 64 of e

P[m], about 2^64 exp(-2^m / Z):   p = u = 2^256;  for i = 1 to 8: u = -u // (Z i), p = p + u;   p = p - 32
                                  for m = 0 to 63:  P[m] = p >> 192;  p = p p >> 256
```

**Mask**(key, base, label) gives 1,280 values mod $`q`$. Value $`p`$ is the 10-byte integer at offset $`10 (p \bmod 13)`$ of F(key, MASK, base + p // 13, label), reduced mod $`q`$.

**Sample**(key, purpose, label, $`V_1`$, $`V_2`$) gives 2,816 integers close to discrete Gaussians ([bound](../proofs/rime.md#appendix-c-tests-samplers-and-tables)) with variance $`V_1`$ in the first part and $`V_2`$ in the second, with no rejection loop. A value is a signed size from an alias table, times $`2^J`$, plus sums of fair bits on $`J`$ lower levels. A variance is a fraction top/den. All products mul(a, b) are a b >> 256, and ONE is $`2^{256}`$.

```text
Ladder(top, den):   J = least J with top <= 496 * 4^J den
    m[l] = least k in 4..14 with top >= THETA[k - 4] (4^l + 2) den, for l < J;  m[0] is rounded up to an even number
THETA = 26000000 750000 75000 15500 5200 1950 920 600 360 260 0
TAN   = 1 2 16 272 7936 353792 22368256 1903757312 209865342976 29088885112832

Weights(top, den):  the masses of the sizes 0 to 255, in units of 2^-104
 1  a_r = sum over l < J of m[l] 4^(r l), for r = 0 to 10;    w = ONE den 4^(J+1) // (4 top - den a_1)
 2  c_r = ONE TAN[r - 1] a_r // ((2r)! 4^(r (J+1))), for r = 2 to 10
 3  d_0 = ONE, d_1 = 0, d_n = (sum over r = 2..n of r mul(c_r, d_(n-r))) // n, for n = 2 to 10
 4  a = u = ONE;  for i = 1 to 80: u = -mul(u, w) // (2 i), a = a + u;    e = ONE, b = mul(a, a)
 5  for y = 0, 1, ... while y < 256 and y^2 4^J den <= 144 top:
        h0, h1, s = ONE, y w, ONE
        for n = 1 to 19:  h0, h1 = h1, mul(y h1 - n h0, w);  if n is odd: s = s + (-1)^((n+1)/2) mul(d_((n+1)/2), h1)
        p[y] = mul(e, s), doubled if y > 0;    e, a = mul(e, a), mul(a, b)
 6  n[y] = p[y] 2^104 // (sum of p), for y >= 1;   n[0] = 2^104 - the sum of these

Table(top, den):  small = the sizes with n < 2^96, large = the others, both in increasing order;  thr = 0, alias[y] = y
    while small is not empty:  s = pop last of small, g = pop last of large;  thr[s] = n[s], alias[s] = g
                               n[g] = n[g] - (2^96 - n[s]);  append g to small if n[g] < 2^96, else to large

Sample:  for i = 0 to 63:
    X = the integer of F(key, purpose, 5 i, label) || ... || F(key, purpose, 5 i + 4, label);   ties = 0
    for lane p = 0 to 43, with the table and ladder of V1 if p < 20 and of V2 otherwise:
        idx = bits p + 44 r of X, r = 0..7 (bit r has weight 2^r);    sign = bit 352 + p;    hi = bits 396 + p + 44 r, r = 0..35
        lo = ((X >> 1980) xor (X >> 2040 + p) xor (X >> 2143 + 2 p)) mod 2^60
        size = idx if hi 2^60 + lo < thr[idx], else alias[idx]
        levels = level l repeated m[l] times, for l = 0..J-1;   F1 = the length of levels for V1, the sum of its m[l]
        fair bit r = bit 2289 + p + 20 r if p < 20, else bit 2269 + 20 F1 + p + 24 r
        x[64 p + i] = 2^J size (1 - 2 sign) + (sum over r of fair bit r times 2^levels[r]) - (sum of 2^levels[r]) // 2
        ties = ties + 1 if hi = thr[idx] >> 60
    if ties >= 4: fail
```

The low bits of different lanes share three pools. They matter only when the high bits tie with a threshold, and up to three ties in one string leave them independent, so a string with four ties fails. This happens with probability under $`2^{-120}`$ for a vector ([proof](../proofs/rime.md#appendix-c-tests-samplers-and-tables)).

## 10. What the caller must ensure

[Table C of the proof](../proofs/rime.md#9-inputs-under-copies-and-at-the-host) lists what the host, the group and relying parties take, and it binds.

- The seed and all fresh bytes are uniform and secret. A party never derives its fresh bytes from a request. Anyone can test a guess of the seed against the identity key and against each box. Seeds with 12 and 16 random bits fall to either test after 2,268 and 35,190 guesses on average (against $`2^{h-1}`$ for $`h`$ bits, at two hashes a guess), and two such seeds forge at 2 of 3, in 8 runs of 8.<sup>[measured](../code/calc/security/attacks-rime-runs.py)</sup> In the forms of this file, a repeated value in Offer, or a snapshot of a party that has made an offer, repeats nonces unless the salt differs. Two responses on one nonce give the share away: at 2 of 3 the key is recovered in 3 of 3 plays, and under another salt it is not.<sup>[measured](../code/calc/security/randomness-rime-sessions.py)</sup> In suite 2 the key falls in 10 of 12 runs after a restart on the same bytes and in 10 of 12 from a snapshot of an offer, and in none under another salt; in bound sessions with no sound co-signer it falls in 21 of 24.<sup>[measured](../code/calc/security/randomness-rime-accept-bits.py)</sup> With bound sessions tk also reads the fresh bytes of Commit, so a nonce meets a second session only if these bytes repeat too or a state between Commit and Reveal is copied. Against these two events the option helps only while each signer set keeps an honest signer that is never used twice, for as long as a copy can exist: the key is recovered once the sound signer is corrupted later (3 of 3) or both are copied (4 of 4).<sup>[measured](../code/calc/security/randomness-rime-bound.py)</sup>
- A party should drop the reply and the states of a Commit whose next handle equals the handle that it served. Both handles are public. In signing this stops a source that always gives the same bytes, but not a restored snapshot or a longer cycle: a stuck source is refused, and a snapshot or a cycle of two values still gives the key.<sup>measured ([script](../code/calc/security/randomness-rime-sessions.py), [crate test](../code/rime/tests/stuck.rs))</sup> It does nothing for key generation, which the locks of the bound option protect only when a sound honest party takes part.
- In forms with offers, before Commit, a party replaces the coordinator's salt by HK("hedge", [seed, salt, fresh], 32), where seed is the party's own seed and fresh is 32 bytes drawn at that moment. A party holds an offer after each Commit, so without this hedge a snapshot of an idle party repeats nonces. With bound sessions it is advice, unless the host keeps the rule on saved machines below. Alone it needs a source outside the image of the machine. The seed keeps others from seeking two salts with one hash, also if they know the fresh bytes. The salt enters tk alone and may be any value. The bounds on paper hold for a hedged salt with their printed terms, Lean proves its static classical bounds for it in suites 1, 2 and 5 with no bound sessions, with one more term for a guess of a seed<sup>[Lean](../lean/ties/Refine/Rime/Hedged.lean "Rime.Tie.hedgedSalt")</sup>, and a step on paper carries its other static classical, adaptive classical and static quantum bounds over in the same way ([proof](../proofs/resets-rime.md#2-cloned-offers-under-the-hedge), Lemma A). A snapshot that holds offers alone then gives new nonces, if the source does not repeat, at a term of $`Q_{\rm off}\,m\,2^{-257}`$ for $`Q_{\rm off}`$ offers and $`m`$ Commits on one handle, $`2^{-97}`$ at most at the printed counts.<sup>[proof](../proofs/resets-rime.md#2-cloned-offers-under-the-hedge), Theorem A; [measured](../code/calc/security/randomness-rime-sessions.py): no key in 3 of 3 plays, and the key in 3 of 3 if the source repeats</sup> A snapshot that holds a state between Commit and Reveal still repeats its nonces and gives the share away.<sup>[measured](../code/calc/security/randomness-rime-sessions.py)</sup> In suite 2, under the hedge, the key falls in 12 of 12 runs from such a snapshot and in none from a snapshot of offers.<sup>[measured](../code/calc/security/randomness-rime-accept-bits.py)</sup> The rule never applies in a form whose coordinator audits nonces: its judge computes tk from its own salt, so a hedged salt there convicts the honest signer, and a snapshot repeats nonces.<sup>[measured](../code/calc/security/randomness-rime-audits.py)</sup>
- No run or state is copied, stored or resumed. Taking a state is atomic, since two requests that race on one state act as a copy.<sup>[measured](../code/calc/security/randomness-rime-sessions.py)</sup> The hedge does not lift this duty: Commit takes no approval, so a coordinator can keep a state waiting between Commit and Reveal at all times.
- On a machine that may be saved or restored, the host reads a value of 16 bytes from outside the process, such that after a copy all copies but one read only values that no other copy reads and no process on this seed has read before. Processes that read one value never draw the same 16 bytes below for one handle or description. Commit takes its request whole, reads the value once, forms fresh as this value followed by 16 drawn bytes, keeps the state with the value and never shows the hedged salt. Reveal takes its request whole, then the state, then reads the value, and refuses unless it is the kept one. Only after this test does a byte leave, a reply get stored or the state return. Sign and Respond may test in the same order, and a run of key generation treats its 32 bytes and each reply alike, with the test ahead of the step and of the raise of the count of runs, which takes a form that holds under copies. If acknowledgements stay on fresh bytes, the classical bounds then hold, with the terms of Theorem A′, under copies at any moment, also beside $`T - 1`$ corrupt parties.<sup>[proof](../proofs/resets-rime.md#21-a-value-from-outside-the-process), Theorem A′; [measured](../code/calc/security/randomness-rime-outside.py): no key in 38 plays, against 14 of 28 under the hedge alone</sup> A generation identifier of a hypervisor serves for snapshots and backups. It sees no fork and no saved process, and a counter does not serve.
- A run of key generation that repeats its bytes, or is copied before it takes the reply to round 3, can open its images on a side branch. Let $`f \ge N - T + 1`$ parties be corrupt, which needs $`N \le 2T - 2`$. If this befalls the runs of the $`T - f`$ honest parties with the lowest numbers, the corrupt parties can plant a key of their own, and honest parties certify it. One run of these parties that is neither copied nor repeated stops it, and for $`f \le N - T`$ one such run of any honest party protects the key, where $`f`$ counts all parties that are ever corrupted ([Theorem C](../proofs/resets-rime.md#4-cloned-runs-with-no-locks)). With bound sessions it must befall all honest runs, and one run that is neither copied nor repeated stops it, if its party is never corrupted, then or later ([Theorem 5](../proofs/rime.md#4-the-theorems)). At $`N = T`$ these are the same runs, so there the locks stop no plant, and with $`T - 1`$ corrupt parties one run is enough ([measured](../security/randomness-local.md#rime)).
- Steps on secrets run in constant time: Sample, Piece, KeyCheck, shares, images, Cell, pads, Accept, Mask, responses and the tests of tags and macs. Time may show [the trace](../proofs/signer-tries.md#1-what-time-shows) of the ML-DSA-87 signer, which tests hints after the low bits ([bound](../proofs/signer-tries.md#4-in-the-proof-of-a-design)). Secrets are erased with their state, as a best effort on stacks and registers. Cells, sd and pads are secret until Reveal, and flags until they are sent. With bound sessions, cells, sd, pads, the gates that cover the own sd and the expected tags stay secret until (V18) passes. A response without its masks is secret for ever: a share is a fraction, so one such response reveals pieces modulo $`L`$, and at 3 of 5 two of them, with two corrupt parties, give the hidden piece modulo 6 in both parts. At ML-DSA-65 this leaves 336 free two-valued variables, bound by 1,536 other two-valued coefficients, which fall to lattice reduction ([estimated](../code/calc/rime/unmasked.py)); at ML-DSA-87 on stock pieces it gives the whole key.<sup>[measured](../code/calc/security/attacks-rime-bare-responses.py)</sup>
- A reply may be sent again as stored bytes, and only to the same request, but never computed again.<sup>[measured](../code/calc/security/randomness-rime-disk.py)</sup> The host files stored replies by requester, gid (pid in key generation), party, step and bytes. The requester names each Offer (also in clear Rime, where it takes one byte), each start of a run, and each Commit where there is no Offer.<sup>[measured](../code/calc/variants/rime_copies_inputs.py)</sup> The coordinator sends a handle in one Commit only, that of a silent signer included. In the forms with a judge, a stored reply to another request convicts its honest sender<sup>[measured](../code/calc/security/attacks-rime-names.py)</sup>, unless each reply travels and is stored behind a hash of gid, the party, the step and the request that it answers, and the coordinator drops a reply under another value ([frames](rime-variants.md#6-the-open-form)). Anyone who reaches a party can use up or open states, so the transport should authenticate coordinators and bound the number of states: a bound alone turns a stranger's flood into a stall in which no session signs.<sup>[measured](../code/calc/security/attacks-rime-blame.py)</sup>
- A seed serves one group description and nothing else, in this design or any other, and it may serve several runs on that description. The host counts the runs on a description and bounds them: any party or the coordinator can end a run after it has seen the key, and each doubling of runs costs the theorem a bit.<sup>[measured](../code/calc/security/attacks-rime-runs.py)</sup> It tests the bound and raises this count in one act before it hands reply 1 to the run, which then signs its coin, and a failure at a later reply, of (V2) or of another check, leaves the count ([proof](../proofs/rime.md#the-count-of-runs), [bound](../proofs/signer-tries.md#4-in-the-proof-of-a-design)). (V2) runs at all four replies, and the network can make it fail after the key has shown: with the raise taken back there, four chosen bits of the key came in 12 plays of 12 under a cap of four runs.<sup>[measured](../code/calc/security/rime-count-taken-back.py)</sup> The raise may be taken back once if (V2) fails at reply 1, but only where no run is copied. A counter that never falls, with (V2) tested ahead of the raise, or a set of identifiers of runs, from which only the act that inserted an identifier removes it, also holds under copies, if all processes of the party share it, it lies outside the image of the machine, and its answer is authenticated and names the party, pid and the run's identifier (the first 32 bytes of its entry of round 1), which the host compares with those of the run.<sup>[measured](../code/calc/security/rime-count-under-copies.py)</sup> The host also caps the starts of runs, by a second count that it raises before the run draws and never lowers; a cap of $`2^{20}`$ keeps all starts under the $`2^{24}`$ of the printed bound. It keeps both counts in a store that no restart or restore lowers, and carries them over to a new description for the same use.<sup>measured ([runs](../code/calc/security/attacks-rime-runs.py), [disk](../code/calc/security/randomness-rime-disk.py))</sup> Whoever may start runs can spend the bound, so the transport authenticates this requester and admits it for one description.<sup>[measured](../code/calc/security/attacks-rime-runs.py)</sup> A party or the network that ends each run after round 2 spends it too, with no culprit, for as long as the requester starts again; a new description does not bring the count down.<sup>[measured](../code/calc/security/attacks-rime-runs.py)</sup> No step enforces these duties. [The proof's model](../proofs/rime.md#3-the-model) assumes the first, and its bound grows with the count.
- The caller counts the sessions that a party binds, signed or not, over all restarts, and stops so that all parties together stay under $`2^{64}`$ for a key.<sup>[measured](../code/calc/security/randomness-rime-disk.py)</sup> No step counts them.
- An error in Sample, Piece, KeyCheck, Filter, Mask or Accept, in a row, in an input of a hash or of F, or in a numbered check need not show in the output, since signatures can still verify.<sup>[measured](../code/calc/security/attacks-rime-accept-factor.py)</sup> An implementation must meet the vectors of whole runs in the forms that it builds, and those of these functions and of the functions that take their place in a variant, and it must test its table of rows. Whole runs hold no false message and no hedged salt, so it must also test the hedge, and that its checks refuse false messages. All signers must map ctilde to the same $`c`$, bit for bit. Masks read ctilde and not $`c`$, so they cancel between builds that differ there, and the sum then reveals pieces modulo $`L`$ in each session where all picks still agree.<sup>[measured](../code/calc/security/randomness-rime-builds.py)</sup>
- Against passing faults, a signer may keep each image that it committed to, derive $`c`$ a second time, and test its response against the image and its share's public image before it masks ([security/randomness-faults.md](../security/randomness-faults.md)). A failure aborts the state. At the bound of six deviations that the linked file prices, an honest response fails about once in $`2^{18.6}`$<sup>[measured, scaled](../code/calc/security/attacks-rime-fault-test.py)</sup>, and such an abort lies outside the theorems. The test moves no byte. It leaves uncovered the sampler, the picks, the tests on single use, approval, openings and tags, the accept test, keys and calls of F, the masks, wrong weights that the test shares, and the verdict of the test itself; under a lasting or repeated fault that verdict leaks.<sup>[measured](../code/calc/variants/rime_pair_fault_inputs.py)</sup> Where $`L \ge 6`$, as at 3 of 5, no proof covers this test. [A test on the inputs one by one](../proofs/rime-faults.md#2-the-theorems) (a digest of nonce and cells, the range and image of the share, a second product), which this file does not specify, runs in Commit, Sign and Respond. Its verdict leaks as well. It has a proof on every row against one fault, under the standard's MSIS and collision resistance of H, and refuses nothing where no fault strikes. [Table D of the proof](../proofs/rime.md#9-inputs-under-copies-and-at-the-host) lists the forms that the test serves and what it reads, and it binds.
- The application approves each Reveal under its gid, and files approvals by gid, since an approval found by name or message alone serves each key on the description: when several runs on one description give several keys, an approval filed by the group's name signs under a key other than the one in use.<sup>measured ([filing](../code/calc/security/randomness-rime-disk.py), [planted key](../code/calc/variants/rime_copies_inputs.py))</sup> An approval serves only the description for which it was given. It names pid too, which the host compares, since no step reads pid at Reveal, and it serves only a process on this pid; or the host takes gid from the data on which Recover passed under this description, since [another group can publish the same gid](../proofs/second-committees-rime-nunatak.md#17-prices-and-limits) as its own.<sup>[computed](../code/calc/security/second-committees-rime-gid.py)</sup> The rule binds each approval that a process can read, also one for another design on the machine ([rule](../proofs/second-committees-rime-nunatak.md#11-games-premises-and-counts)). Each host also takes the key at each place from the party that holds it, in a statement that names group and list, as [the definitions](definitions.md#reports-and-committees) ask of all designs. A publication of the group names pid, gid and a number that the group raises. The host files number and gid by pid, takes them from the group of this description alone and ignores a number that is not higher. A new gid ends the states and waiting repairs under the old one, and uses and counts stay spent. With no approval the host does not call Reveal, since empty strings approve the empty message: a host that passes empty strings, with the published gid and the set of the request, gets a stock signature on the empty message.<sup>[measured](../code/experiments/attacks-rime/tests/hosts.rs)</sup> One approved session can give several signatures on its message, even if the coordinator reports a failure: 4.0 to 5.4 distinct signatures a session among honest signers, and 8.2 and 26 beside $`T - 1`$ corrupt ones at 2 of 3 and 3 of 5, as means over 4 to 16 sessions a row, and four at most in suite 2.<sup>measured ([signatures](../code/calc/security/attacks-rime-signatures.py), [disk](../code/calc/security/randomness-rime-disk.py), [suite 2](../code/calc/security/attacks-rime-accept-bits.py))</sup>

## 11. Sizes and test vectors

Table 3 follows from the lengths above. Measured bytes, rounds and times for a whole signature are in [benchmarks](../benchmarks).

**Table 3.** Sizes in bytes, for a name of four bytes. Key generation counts what party 1 sends, the busiest, without its acknowledgement of 4,627 bytes.<sup>[computed](../code/calc/rime/constants.py)</sup>

| T of N | pieces | key generation | recovery data | Commit reply, suite 1 | Commit reply, suite 2 |
|-|-|-|-|-|-|
| 2 of 2 | 2 | 17,462 | 23,955 | 23,168 | 9,728 |
| 2 of 3 | 3 | 23,766 | 36,134 | 27,008 | 11,648 |
| 2 of 4 | 4 | 30,134 | 48,505 | 32,768 | 13,568 |
| 2 of 5 | 5 | 36,566 | 61,068 | 34,688 | 15,488 |
| 3 of 3 | 3 | 19,254 | 36,038 | 59,648 | 23,168 |
| 3 of 4 | 6 | 30,038 | 57,337 | 92,288 | 34,688 |
| 3 of 5 | 10 | 45,462 | 83,468 | 144,128 | 53,888 |
| 4 of 4 | 4 | 21,046 | 48,249 | 159,488 | 59,648 |
| 4 of 5 | 10 | 36,310 | 83,148 | 409,088 | 149,888 |
| 5 of 5 | 5 | 22,838 | 60,588 | 468,608 | 171,008 |

The Python reference in [code/rime/reference](../code/rime/reference) follows this file step by step, and the Rust crate in [code/rime](../code/rime) meets the same [vectors](../code/rime/vectors) for the forms that it builds. Each folder says what it covers.
