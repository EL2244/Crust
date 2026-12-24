# Nilas: specification

Nilas is a threshold signature scheme for as many as 128 parties, and this document is its specification. Its output is a standard ML-DSA-65 signature under a short-lived key, and the unmodified FIPS 204 verifier accepts it. A key is retired by design when its [leakage budget](../security/randomness-local.md) (the key's budget, from which the ledger debits the leakage of its responses, since parties sign with no rejection step) runs out. The design is laid out in [the page on Nilas](../ideas/test-skipped/nilas.md), while [proofs/nilas.md](../proofs/nilas.md) holds the security proof and the [Lean statement](../lean/Nilas/Statement) sits in the Lean tree. Nilas is implemented as the [crate](../code/nilas) in [code/nilas](../code/nilas), and the [benchmark rows](../benchmarks/designs/nilas.md) record its measurements.

Exactly $`T`$ of the $`N`$ parties on a member list build a key by summing fresh Gaussian shares. Each of these parties signs the new public key with its long-term identity key, and the resulting signature is known as that party's *vouch* for the key. The parties go on to sign messages in two rounds, with no rejection step, until the key's leakage budget is used up. All messages are routed via an untrusted coordinator. A verifier has the member list and checks one certificate per key and one FIPS 204 signature per message. A party's *host* is the machine, or the calling program, that runs it.

## 1. Conventions

The words "must" and "must not" mark requirements. Names from FIPS 204 have the meaning that the standard gives them for ML-DSA-65: $`q`$, $`d = 13`$, $`\gamma_1`$, $`\gamma_2`$, $`\beta`$, $`\omega = 55`$, $`H`$ (SHAKE256), ExpandA, Power2Round, HighBits, LowBits, UseHint, SampleInBall, RejNTTPoly, SimpleBitPack, pkEncode, w1Encode and sigEncode. Polynomials have 256 coefficients and are multiplied with $`X^{256} = -1`$, whether over the integers, modulo $`q`$ or modulo $`2^{b_w}`$. `A y` is the product in that ring, computed through the transform, as FIPS 204 forms it. `|x|` is the largest size of a coefficient of `x`, taken in centred form. For a context string, `|ctx|` is its length in one byte, and the `0` that precedes it in `mu` is one byte. Integers are little-endian. `||` joins byte strings. Parties are numbered 1 to $`N`$ in one byte. A signer set `S` is $`T`$ rising numbers, and `S[j]` is its $`j`$-th element. A step that *aborts* returns an error and sends nothing else, and it changes state only where the step says so. The tests within one line may be made in any order.

**Hash functions.** `G(label, x)` is the output stream of cSHAKE256 (NIST SP 800-185) on `x`, with the empty function name and the customization string `"nilas/" || label`.

| Label | Input (bytes) | Output |
|-|-|-|
| `rho` | `domain` (32) | `rho` (32) |
| `list` | the encoded list | `lid` (64) |
| `draw-share` | `seed` (64), `lasting` (64), `lid`, `i` (1) | `op` (48), `hedge` (64), draws of `s1`, then `s2` |
| `share` | `lid`, `i`, `op` | `cm` (64), then a pad modulo $`q`$ |
| `key` | `lid`, `T` (1), `S`, $`T`$ digests, `salt` (32), `terms` | `kid` (64) |
| `turn` | `kid` | $`T`$ exponents `a[1..T]` |
| `draw-nonce` | `seed` (64), `hedge`, `kid`, `made` (4) | `op` (48), draws of `y1`, then `y2` |
| `nonce` | `kid`, `i`, `op` | `cm` (64), then a pad modulo $`2^{b_w}`$ |
| `spin` | `kid`, `mu` (64), `salt` (32), $`T`$ digests | $`T`$ exponents `g[1..T]` |

An exponent is two bytes, reduced modulo 512. A pad modulo $`q`$ is six polynomials. Each polynomial takes candidates as RejNTTPoly does: three bytes per candidate with the top bit cleared, and a candidate of $`q`$ or more is dropped. Bytes are read from the stream 168 at a time, which is not the rate of cSHAKE256. The first read starts right after `cm`, and each polynomial starts on a new read. The values are coefficients as they stand, with no transform. The code stops after six reads for one polynomial and fills it with zeros, which happens with probability under $`2^{-546}`$ per polynomial. A pad modulo $`2^{b_w}`$ is $`192 b_w`$ bytes, unpacked as below. All keys of a deployment share `A = ExpandA(rho)`, and `A1` is its first column, as coefficients. A deployment draws `domain` once, by a coin toss or from a public beacon, so that nobody chooses it. Each party and coordinator keeps it in its configuration, and verifiers need not know it. The code stops after six reads for one entry of `A` too and fills it with zeros. A party goes on there, which is safe since nobody chooses `domain` and so each entry is cut with probability under $`2^{-546}`$.

**Encodings.** Vectors are packed with SimpleBitPack, one polynomial after another. A vector modulo $`q`$ takes 23 bits per value (4,416 bytes), and a receiver must refuse a value of $`q`$ or more. A vector modulo $`2^{b_w}`$ takes $`b_w`$ bits per value. A response `z` is packed as $`(z + 2^{b_z - 1}) \bmod 2^{b_z}`$ at $`b_z`$ bits, and is read back as the packed value less $`2^{b_z-1}`$. `F` is $`T`$ digests and `ops` is $`T`$ openings of 48 bytes, both in the order of `S`. A receiver must refuse a message of any length other than the one given here.

- **List:** identity suite (1 byte: 65 for ML-DSA-65, 87 for ML-DSA-87, which fixes the lengths of keys and vouches), $`T`$ (1), $`N`$ (1), `not_after` (8), $`N`$ public keys, with $`2 \le T \le N \le 128`$. Whoever reads a list must refuse any other form. Parties, coordinators, verifiers and approvers must all refuse a list in which the same key appears more than once, because a single vouch would then fill every place held by that key. In that case one corrupt holder at three places forges, and an honest key at two places signs on one [approval](../ideas/ground/definitions.md), the application's acceptance of one request <sup>[measured, 3 of 3 each](../code/calc/security/attacks-nilas-keys.py)</sup>. Whoever writes a list must test the length of each key before adding it <sup>[measured](../code/experiments/attacks-general/variants/joins-keys-nilas.out)</sup>, and must make sure that $`T`$ keys mean $`T`$ holders. Whoever writes or approves a list refuses a [blank](definitions.md#blank-keys) key, and no vouch verifies under one, since anyone could vouch at its place ([test](../code/nilas/tests/blank.rs)).
- **Terms:** `not_before` (8), `not_after` (8), a length (1) and up to 255 bytes of the application. Dates are in the application's unit, such as seconds or block heights. Terms *fit* a list if `not_before <= not_after <= list.not_after`.
- **Statement:** `stmt = lid || T || S || pk || terms`, with `pk` of 1,952 bytes.
- **Certificate:** `T || S || pk || terms || vouch[1] || ... || vouch[T]`.

## 2. Parameters

The threshold selects the first row with $`T \le T_{\max}`$. A coefficient with weights $`(u_1, \dots, u_r)`$ is $`\sum_k u_kx_k`$ for independent base draws $`x_k`$, so its deviation is $`12.8 \lVert u\rVert_2`$. The share's first part has weights $`(1, 7)`$ in all rows. *Steering* is the choice, in Challenge (section 3), among 16 offsets of the one whose low bits come least within $`R`$ of the rounding boundary.

**Table 1.** Rows. A run has at most $`L = \lfloor B/49\rfloor`$ nonces, and $`R`$ is the radius of steering. The last column gives the deviations that a share keeps after its budget is spent, rounded down <sup>[computed](../code/calc/short-keys/rows.py)</sup>.

| $`T_{\max}`$ | $`u_{s_2}`$ | $`u_{y_1}`$ | $`u_{y_2}`$ | $`b_w`$ | $`b_z`$ | $`B`$ | $`L`$ | $`R`$ | posterior |
|-|-|-|-|-|-|-|-|-|-|
| 3 | 1, 5 | 1, 7, 49, 346, 949 | 1, 7, 49, 277 | 9 | 18 | 227,400 | 4,640 | 46,818 | 26.00; 7.50 |
| 5 | 1, 5 | 1, 7, 49, 346, 949 | 1, 7, 49, 277 | 10 | 18 | 227,400 | 4,640 | 46,030 | 26.00; 7.50 |
| 9 | 1, 5 | 1, 7, 49, 346, 949 | 1, 7, 49, 277 | 11 | 18 | 227,400 | 4,640 | 48,312 | 26.00; 7.50 |
| 17 | 1, 4 | 1, 7, 49, 346, 631 | 1, 7, 49, 195 | 11 | 18 | 115,500 | 2,357 | 48,762 | 26.02; 7.50 |
| 33 | 1, 3 | 1, 7, 49, 346, 363 | 1, 7, 49, 133 | 12 | 17 | 56,400 | 1,151 | 47,824 | 26.01; 7.51 |
| 67 | 1, 3 | 1, 7, 49, 346 | 1, 7, 49, 85 | 12 | 17 | 27,100 | 553 | 48,537 | 26.02; 7.51 |
| 128 | 1, 2 | 1, 7, 49, 243 | 1, 7, 49, 51 | 13 | 16 | 13,600 | 277 | 47,776 | 26.06; 7.52 |

**Base draw.** Put $`r(k) = \exp(-25k^2/8192)`$, $`Z = 1 + 2\sum_{k=1}^{143}r(k)`$, $`m_k = \lfloor 2^{128}r(k)/Z\rfloor`$ and $`\mathsf{thr}_k = m_k + \dots + m_{143}`$. A draw reads 16 bytes as an integer $`x`$. Its lowest bit is the sign (1 is negative), and its size is the number of $`k \in [1, 143]`$ with $`\lfloor x/2\rfloor \lt \mathsf{thr}_k`$. `Draw(stream, u, n)` fills $`n`$ polynomials in order, from the first unread byte of the stream. For each polynomial it reads 256 base draws for $`u_1`$, then 256 for $`u_2`$, and so on.

**Rounding.** On each coefficient, $`\mathsf{Enc}(w) = \lfloor (2^{b_w+1}w + q)/2q\rfloor \bmod 2^{b_w}`$ for $`w \in [0, q)`$, and $`\mathsf{Dec}(x) = \lfloor(2qx + 2^{b_w})/2^{b_w+1}\rfloor`$.

## 3. Shared functions

```text
OpenSum(label, scope, S, F, ops, e, sum):        # modulo q or modulo 2^bw
 1. for j = 1..T: (cm, pad[j]) = G(label, scope || S[j] || ops[j]); abort if cm != F[j]
 2. return sum - X^e[1] pad[1] - ... - X^e[T] pad[T]

Challenge(w, mu):
 1. for kappa = 0..15:
      score[kappa] = sum over all coefficients x of LowBits(w + X^kappa A1)
                     of max(0, R + |x| - gamma2)^2
 2. kappa = the least index with the least score
 3. w1 = HighBits(w + X^kappa A1)
 4. ctilde = H(mu || w1Encode(w1), 48);  c = SampleInBall(ctilde)
 5. return (kappa, w1, ctilde, c)

Charge(c):                                       # COS[k] = round(2^16 cos(pi k / 256))
 1. for j = 0..127:
      re = sum over k of c[k] COS[k (2j+1) mod 512]
      im = sum over k of c[k] COS[(k (2j+1) + 384) mod 512]
      e[j] = (|re| + 25)^2 + (|im| + 25)^2
 2. return e
```

`e[j]` is an upper bound on $`2^{32}\lvert c(\zeta_j)\rvert^2`$ at the complex root $`\zeta_j = e^{i\pi(2j+1)/256}`$, and it never exceeds $`2402 \cdot 2^{32}`$. SampleInBall reads at most 256 bytes of its stream. These run out with probability under $`2^{-256}`$, and then the challenge keeps fewer than 49 signs and the session fails. A party may abort there, as [the interface](mldsa-interface.md) asks in general, or it may answer: the [ledger](../security/randomness-local.md), which debits the leakage from the key's budget inside the run, charges such a challenge like any other, and no verifier accepts the result.

## 4. Key generation

Party $`i`$ holds its identity key, the list and a 64-byte secret `lasting` that is drawn apart from the identity key. A *run* is the state below, for one key. It must live in the memory of one process and must never be stored, copied or restored. The inputs of each step come in three groups: the state that the step takes, the coordinator's request, and what the party's own application approves. The request repeats the terms or the message, so that a party binds only what the coordinator sent; a disagreement is a refusal and never a ground for an accusation (without these tests an honest party is named <sup>[measured, 3 of 3 each](../code/calc/security/attacks-nilas-blame.py)</sup>). The application may read the request first, and it supplies the list of an Offer. A run keeps to the domain, the list and the row of its Offer. A request of a wrong length aborts at the step's first test of the request, and has the effect of any abort there. A lost reply may be sent again from a cache keyed by the requester, the run, the step, the named offer or nonce, and the bytes of the request. The requester names each offer and nonce when it asks for one, names are scoped to the requester and never repeat, also after a restart, and the host makes at most one offer or nonce under each name. Without the scoping an honest party looks silent <sup>[measured, 3 of 3](../code/calc/security/attacks-nilas-blame.py)</sup>. So a copy of a request is served from the cache or dropped with no step run, unless the first try aborted with no change of state. The coordinator keeps the first reply for each name and step, and drops any other. Only the host repeats line 6 of Finish. The request for an offer also names `lid` and `rho`, and the host refuses unless they are those that the application supplies. An offer that rides on a reply is on the list and domain of that run. The host makes it only if these are still the application's, and counts it in the rate.

```text
Offer(list, i)                                   reply: cm || body (4,480 bytes)
 0. the caller makes sure that the list holds the party's identity key at index i
 1. seed <- 64 fresh bytes;  st = G(draw-share, seed || lasting || lid || i)
 2. op = st[0..48);  hedge = st[48..112);  s1 = Draw(st, (1,7), 5);  s2 = Draw(st, u_s2, 6)
 3. (cm, pad) = G(share, lid || i || op);  body = A s1 + s2 + pad mod q
 4. keep (lid, i, s1, hedge, op, cm); erase seed, st, s2, pad and each value formed on the way to body that is not kept

Open(offer; terms0 || S || F || salt || sum; terms)              reply: op (48 bytes)
 1. abort if the offer was taken before; take it; an abort below ends the run
 2. abort unless terms0 = terms, S rises within 1..N, S[p] = i for some p,
    F[p] = cm, sum is below q and terms fit the list
 3. kid = G(key, lid || T || S || F || salt || terms);  a = G(turn, kid)
 4. keep (S, p, kid, hedge), s1 = X^a[p] s1, made = 0, and for Finish (F, sum, terms, a)

Finish(run; ops)                                 reply: vouch
 1. abort unless Open has passed and Finish has not run; an abort in line 2 ends the run
 2. t = OpenSum(share, lid, S, F, ops, a, sum)
 3. (t1, t0) = Power2Round(t);  pk = pkEncode(rho, t1);  tr = H(pk, 64)
 4. keep tr, stmt, revealed = 0, answered = 0, ledger[0..127] = 0
 5. abort unless the list holds the party's identity key at index i;
    the caller ends the run at this abort
 6. vouch = ML-DSA.Sign(identity key, stmt, ctx = "nilas/vouch"), hedged;
    this line alone may be repeated
```

The coordinator collects $`T`$ offers, draws `salt`, derives `kid` and `a`, and sends `F = (cm[1], ..., cm[T])` with `sum = X^a[1] body[1] + ... + X^a[T] body[T] mod q`. It tests each opening against its digest, keeps the rotated public shares `t[j] = X^a[j] (body[j] - pad[j])`, forms `pk` from their sum and forwards the openings. It tests each vouch and writes the certificate. Nobody tests the sum. Whatever sum a party receives, the key that it vouches for holds its own share. A coordinator can add a share of its own and so make itself a needed signer <sup>[measured, 3 of 3 under all rules](../code/calc/security/attacks-nilas-keys.py)</sup>.

Only the coordinator that took the offers over its own channels holds the true `kid` and `t[j]`, so only that coordinator may identify a cheater under this key; were runs to serve another coordinator, it would name an honest party on a false record <sup>[measured, 3 of 3](../code/calc/security/attacks-nilas-blame.py)</sup>. It identifies the sender of a reply of a wrong length, of an offer with a value of $`q`$ or more, or of a false opening or vouch, and the party that line 4 of Combine finds. A new coordinator makes a new key.

Under the contexts `"nilas/vouch"` and `"nilas-87/vouch"` an identity key must sign nothing but vouches, whichever parameter set it serves, since one list parses for both; otherwise $`T - 1`$ corrupt signers forge through each of four uses <sup>[measured, 3 of 3 each](../code/calc/security/attacks-nilas-keys.py)</sup>. Under other contexts the key may serve other uses. It must not serve an interface that takes `mu` or a formatted message from outside. An offer needs no signer set, so a party may hand out an offer ahead of time.

## 5. Signing

```text
Commit(run)                  any time after Open;  reply: cm || body (64 + 192 bw bytes)
 1. abort unless Open has passed and made < L; the host aborts at 2 n_o unrevealed nonces of this run
 2. seed <- 64 fresh bytes;  st = G(draw-nonce, seed || hedge || kid || made);  made += 1
 3. op = st[0..48);  y1 = Draw(st, u_y1, 5);  y2 = Draw(st, u_y2, 6)
 4. (cm, pad) = G(nonce, kid || i || op);  body = Enc(A y1 + y2) + pad mod 2^bw
 5. keep the nonce (y1, op, cm); erase seed, st, y2, pad and each value formed on the way to body that is not kept

Reveal(run, nonce; salt || F || sum || |ctx0| || ctx0 || M0; ctx, M)   reply: op (48 bytes)
 1. take the nonce: it is gone after this step
 2. abort unless (ctx0, M0) = (ctx, M), the run is finished and made this nonce,
    F[p] = cm and revealed < L
 3. mu = H(tr || 0 || |ctx| || ctx || M, 64);  revealed += 1
 4. keep the bound nonce (y1, mu, salt, F, sum)

Answer(run, bound nonce; ops)                    reply: z (160 bz bytes)
 1. take the bound nonce: it is gone after this step, whatever follows;
    abort unless this run bound it
 2. g = G(spin, kid || mu || salt || F)
 3. w = Dec(OpenSum(nonce, kid, S, F, ops, g, sum))
 4. (kappa, w1, ctilde, c) = Challenge(w, mu);  e = Charge(c)
 5. open = revealed - answered - 1
    abort unless ledger[j] + 2402 * 2^32 * open + e[j] <= B * 2^32 for all j
 6. ledger += e;  answered += 1
 7. z = X^g[p] y1 + c s1 over the integers, with s1 as rotated in Open
```

The coordinator takes one commitment from each signer, draws `salt`, derives `mu` and `g`, and sends `F` with `sum = X^g[1] body[1] + ... + X^g[T] body[T] mod 2^bw`. It tests the openings and computes the challenge as the parties do. It then applies line 5 of Answer to the challenge on its own ledger, counting each other session that it has not combined as open. If that line fails, it retires the key and sets nobody aside. With the rule on further Reveals below, this test is at least as strict as that of an honest party, so a later refusal is the party's own. If the line passes, the coordinator forwards the openings and combines the responses.

```text
Combine(z[1..T]):
 1. z = z[1] + ... + z[T] + (X^kappa, 0, 0, 0, 0)
 2. w' = A z - c t1 2^d mod q;  h = 1 where HighBits(w') != w1, else 0
 3. if c has 49 signs, |z| < gamma1 - beta, h has at most 55 ones and UseHint(h, w') = w1:
      return sigEncode(ctilde, z, h)
 4. if some z[j] fails TestResponse: the first such party S[j] is a cheater
 5. else no cheater is identified: start a new session on fresh nonces
```

The transport names the run and the nonce that a request or a reply is for. A host keeps each run's nonces with that run and looks a nonce up only there, so a request to one run never takes a nonce of another (if it could, and names were not scoped to the requester either, the nonce would be burnt and the honest party would look silent <sup>[measured, 3 of 3](../code/calc/security/attacks-nilas-blame.py)</sup>). An approval is given to one run, so it names the key, and it serves one Reveal. A host files runs and approvals by `lid`, the party's index and the `kid` that the party formed, and never by `pk` (filed by `pk`, two parties on one machine give no signature and an honest party is set aside <sup>[measured, 3 of 3](../code/calc/security/attacks-nilas-blame.py)</sup>). A host that keeps the count of section 7 refuses an Offer, before its call of the store, if it holds a run under the digest of this offer, and it forgets a digest only in the act that erases all that is filed under its run, since two runs on one repeated seed can have one `lid`, index and `kid` ([model](../proofs/short-keys-count.md#1-model)). Since `kid` leaves `sum` out, a host ties a run to a certificate only if the certificate passes on the run's own list and its fields, with that `lid`, give the run's `stmt`. A credential of [a root](nilas-root.md) names no signer, so a host ties a run to it only if it passes and its `lid`, `pk` and terms are those of the run's `stmt`. Otherwise an approval signs under another key, or under a key that two signers never vouched for <sup>[measured, 3 of 3 each](../code/calc/security/attacks-nilas-keys.py)</sup>.

**Schedules.** A Commit rides on the reply to Open and on each reply to Answer, so a signature takes two rounds once the message is known. Finish may travel with the first Reveal, so with offers made ahead the first signature under a new key takes three rounds. The party then runs Finish first, and the Reveal only if Finish passed. Each bundled step replies for itself, so a response goes out also when the Commit beside it aborts. Sessions may overlap. Each Reveal that has no answer holds back 2,402 units of the budget, for as long as it stays open, or for good if it is dropped. The coordinator adds the charge of each session that it combines to a ledger of its own, whether or not a signature comes out. Let $`n_o = \lfloor (B - 450)/2402 \rfloor + 1`$. The coordinator asks for no Commit past $`L`$ or past $`2 n_o`$ unrevealed nonces, where a nonce counts as unrevealed from the sending of the request for it until its opening has arrived. It retires the key at $`L`$. It asks a party for a Commit that does not ride on Open only once that party's reply to Open has arrived, and it sends a Reveal that does not travel with Finish only once it holds all vouches. It sends the next Reveal only if two conditions hold: at least 450 units are left at each root, beside 2,402 for each session that is open; and each session that it has tested and not combined still passes that test with the new one counted as open. If either fails with no session open, it replaces the key. On a new key this allows $`n_o`$ sessions at once, 6 in the last row and 95 in the first. A refusal counts as silence and accuses nobody, so a host must not pass it on as an empty reply. A coordinator may also test each opening, vouch and response as it arrives, which a schedule with no deadlines rewards. It drops an unopened offer once the time of erasure, less the delay, has passed since it first sent the request that brought it. It drops a key at its last date, less the delay, and sets nobody aside for either drop. The *delay* bounds the time from the first sending of a request until an honest party has run its step, plus the largest difference between the clocks of such a party and of the coordinator. This difference counts twice at the drop of an offer, since it can change its sign while the offer waits. The coordinator keeps within the rate of offers and sets nobody aside for a refused riding offer. It adds twice the delay to each window of a party, since a request can run late and the difference can change its sign. It counts the window from the latest of three events: its last sending of a request for an offer (riding or not), the arrival of the last offer, and a restart. It sets aside a party that is silent or identified and makes a new key with others, from the offers in stock ([progress](../proofs/nilas.md#8-correctness-identifiable-abort-progress-and-what-lies-outside)). Progress needs four more rules on the schedule ([proof](../proofs/nilas-progress.md#4-progress-to-a-signature)); unforgeability does not read them. R1: no second Reveal under a key until its first session is combined. R2, with deadlines: the drop of a key lies after the deadlines of key generation and of the first session. R3, with and without deadlines: offers stay in stock for over the window plus twice the delay plus two round trips after their request (one round trip with no rate), and the coordinator asks for an offer as soon as the window allows once no untaken offer, in stock or on its way, has its drop over a round trip ahead; this request makes no party busy. R4, without deadlines: no key reaches its drop before 1,485 further keys have started (at 17 of 25; with no rate, a life of over 4,785 round trips serves). With deadlines keys run in turn. Without them the coordinator tests replies as they arrive, starts a key exactly when $`T`$ parties are not busy and have offers in stock, and line 5 of Combine starts no session. The crate leaves the schedule to its caller.

**Testing a response.** Let `z` be the response of `S[j]`, with `body[j]` and `pad[j]` of its nonce, and let `e = Charge(c)`. Put `z' = X^g[j] Dec(body[j] - pad[j] mod 2^bw) + c t[j] - A z`, centred modulo $`q`$. `TestResponse` passes if all five hold, with the bounds of Table 2.

1. Every coefficient of `z` has size at most $`z_{\sup}`$.
2. Each polynomial of `z` has squared norm at most $`z_{\mathrm{poly}}^2`$.
3. Every coefficient of `z'` has size at most $`e_{\sup}`$.
4. `z'` has squared norm at most $`e_{\mathrm{norm}}^2`$.
5. For each $`j' \lt 128`$, form $`\alpha = \lfloor(\sum_k x_k \mathsf{COS}[k(2j'+1) \bmod 512] + 2^{15})/2^{16}\rfloor`$ and $`\alpha'`$ likewise at $`+384`$, for each polynomial $`x`$ of `z'`. The sum of $`\alpha^2 + \alpha'^2`$ over the six is at most $`147 \cdot 128 (v_0 + v_s\lceil e[j']/2^{32}\rceil)`$.

**Table 2.** Bounds of the test. For each run and Reveal number fixed ahead, an honest response fails the test with probability under $`2^{-64}`$ plus one MLWE advantage <sup>[proof](../proofs/nilas-progress.md#2-false-accusations); bounds [computed](../code/calc/short-keys/rows.py)</sup>. These chances add over all such pairs and not over the responses made, since cheaters choose by their silence what goes on.

| $`T_{\max}`$ | $`z_{\sup}`$ | $`z_{\mathrm{poly}}`$ | $`e_{\sup}`$ | $`e_{\mathrm{norm}}`$ | $`v_0`$ | $`v_s`$ |
|-|-|-|-|-|-|-|
| 3 | 130,955 | 304,752 | 62,205 | 276,280 | 35,304,265 | 4,260 |
| 5 | 130,955 | 304,752 | 45,219 | 200,888 | 18,557,069 | 4,260 |
| 9 | 130,955 | 304,752 | 39,857 | 177,089 | 14,369,588 | 4,260 |
| 17 | 93,513 | 217,625 | 29,829 | 132,575 | 8,028,325 | 2,786 |
| 33 | 65,488 | 152,423 | 20,161 | 89,663 | 3,649,264 | 1,639 |
| 67 | 45,657 | 106,325 | 14,821 | 65,996 | 1,934,842 | 1,639 |
| 128 | 32,707 | 76,345 | 10,207 | 45,497 | 915,272 | 820 |

## 6. Verification

```text
CheckCertificate(list, cert):                    once for each key
 1. abort unless the keys of the list differ, the first byte is the T of the list
    and cert parses at its exact length
 2. abort unless S rises within 1..N and terms fit the list
 3. abort unless, for j = 1..T, list.key[S[j]] is not blank (section 1) and
    ML-DSA.Verify(list.key[S[j]], stmt, vouch[j], ctx = "nilas/vouch") passes
 4. return (pk, terms)

Verify(pk, terms, now, ctx, M, sig):             for each message
 1. return not_before <= now <= not_after and ML-DSA.Verify(pk, M, sig, ctx)
```

The verifier must take the list from a source that it trusts. It keeps a checked key together with `lid`, `S` and the terms, where the adversary cannot write, since another list can certify the same `pk` (a signature then passes for the first list after the last date of the key <sup>[measured, 3 of 3](../code/calc/security/attacks-nilas-keys.py)</sup>). The application tests the free bytes of the terms. If a list serves two deployments, the application also compares `rho`, the free bytes or the context; else a signature of the other deployment passes <sup>[measured, 3 of 3](../code/calc/security/attacks-nilas-keys.py)</sup>. The context string is the application's, and may be empty. If `now` is a past date, as for a verifier that replays a chain, identity keys that leak after the list has ended still certify keys for that date: a forgery passes toward a verifier that reads a past date in 3 of 3 runs, and in none toward one that reads its clock <sup>[measured](../code/calc/security/attacks-nilas-keys.py)</sup>.

## 7. What an implementation must ensure

| Duty | Else |
|-|-|
| A run's state is never copied, resumed from a snapshot or written out | One nonce answers two challenges, and $`(c - c')\mathbf{s}_1^{(i)}`$ shows the share; beside $`T - 1`$ corrupt signers a copy or a return after Commit forges, in 3 of 3 runs and in none with no copy or after a restart from the disk <sup>[measured](../code/calc/security/attacks-nilas-signing.py), [resets](../code/experiments/resets)</sup>. A second ledger doubles the leak: at $`T = 17`$ one copy gives 4,470 sessions and a leak of 1.97 budgets, against 2,250 and 1.00 with none <sup>[measured](../code/calc/security/randomness-nilas-ledger.py)</sup>. |
| A host that cannot rule out a return to an older state keeps a count of openings for each run, under the digest of its offer, in a monotonic store that no such return reaches. Offer makes the count and refuses if it exists. Each opening leaves only after one atomic step has compared the count with the one in memory and raised it, and a missing or other count ends the run, as does each call of a step that the store refuses or leaves with no answer, and the host wipes the reply that it held back. This step comes last, once Open or Reveal has kept its request (line 4). The call of the store is part of the step Offer, Open or Reveal: the run serves no other step, and the reply enters no cache, until it has passed. A count is kept at least to the list's last date, and then gives way only to one lasting mark on `lid`, which Offer tests. [Tables C and D on copies](../proofs/resets-short-keys.md#9-the-hosts-count) list the inputs of host and store, and bind where they ask more. To stop later Opens and Reveals of a run, close its count as they say, and do not delete it. After a return, nonces that were revealed can still be answered, with the same bytes unless a step is faulty: a second response leaves, equal to the first <sup>[measured, 3 of 3](../code/calc/security/attacks-nilas-signing.py)</sup>. Under this duty Theorems A and B of the proof and its Corollary 1 hold with returns at any time after the set-up, with small added terms, for classical and quantum queries <sup>[proof](../proofs/short-keys-count.md#2-theorems); [Lean](../lean/Nilas/Statement/Returns.lean "Nilas.Returns.oneLine") for the rules of the count alone</sup>, if no step is faulty, the identity key, `lasting` and the key of the link come once from fresh bytes, the store is never set back, the key of its link is neither read nor written, a call whose tag fails gets no answer, and the host keeps the rule on digests of offers in section 5 | Nonces that are revealed, restored and answered once [forge](../security/randomness-local.md#one-answer-can-be-enough) over many open sessions <sup>[measured](../code/calc/security/randomness-nilas-one-answer.py)</sup>, and each return gives a whole budget: on the last row of Table 1 with an ideal store, two returns leak above 2.5 budgets in 3 of 3 runs, and with the count the first Reveal after a return is refused <sup>[measured](../code/calc/security/randomness-nilas-ledger.py)</sup> |
| Each step is atomic, and takes its offer or nonce before it replies | Two Reveals on one nonce answer two challenges, which shows the share. An offer that opens twice gives the share a second ledger <sup>[proof, Lemma 1](../proofs/nilas.md)</sup>, and a false sum sent after the first opening cancels the share, so $`T - 1`$ corrupt parties hold the key. The two Reveals and the false sum each forge beside two corrupt signers in 3 of 3 runs, and in none under the rule <sup>[measured](../code/calc/security/attacks-nilas-signing.py)</sup>. Steps that run two at a time lose counts and charges, and the leak passes 1.5 budgets in 3 of 3 runs, and in none under the rule <sup>[measured](../code/calc/security/randomness-nilas-ledger.py)</sup> |
| The opening of an offer or a nonce, and the vector under its pad, are as secret as a share until the opening leaves, and until then no copy but the run's own outlives a step | One read lets $`T - 1`$ parties cancel the honest share under its vouch, which plants a key and forges in 3 of 3 runs for each read and in none with no read <sup>[measured](../code/calc/security/attacks-nilas-keys.py)</sup>, or choose the challenge: after a read of the opening, or of the vector under the pad, a challenge fixed ahead is answered in 3 of 3 runs each and in none with no read <sup>[measured](../code/calc/security/attacks-nilas-signing.py)</sup> |
| The seed of an Offer never repeats on one list, in any domain | The public share is known before the second Open, so $`T-1`$ corrupt parties cancel it and hold the key: a planted key and a forgery in 3 of 3 runs, and none on fresh seeds <sup>[measured](../code/calc/security/attacks-nilas-keys.py)</sup>. Across two domains the two offers differ by $`(\mathbf{A} - \mathbf{A}')\mathbf{s}_1^{(i)}`$, which shows the share at once, from the two offers alone, with a forgery beside two corrupt signers <sup>[measured, 3 of 3](../code/calc/security/attacks-nilas-keys.py)</sup> |
| Seeds are uniform and secret, or `lasting` stays secret from all reads of runs and is loaded only under a check value ([stores](definitions.md#stores)), since a torn store gives a value that others know | The share can be computed, and a forgery follows in 3 of 3 runs <sup>[measured](../code/calc/security/attacks-nilas-keys.py)</sup>. Once a share is drawn well, `hedge` and `made` keep its nonces secret and apart under any source: with both kept, known or stuck sources after key generation give no forgery, while without `hedge` a known seed forges from one response and without `made` a stuck source forges from two <sup>[measured, 3 of 3 each](../code/calc/security/attacks-nilas-signing.py)</sup> |
| The source of seeds keeps its state outside the memory of runs, this state does not give earlier seeds again, and runs that share memory count as read together | A read of one run gives the seeds of later ones, and a later read of the source and of `lasting` rebuilds erased runs; a forgery follows under a later key, and under an erased run, in 3 of 3 runs each <sup>[measured](../code/calc/security/attacks-nilas-keys.py)</sup> |
| Nobody chooses `domain`, and a party takes it from its own configuration | Whoever picks among many matrices, or hands a party one, is outside the proof |
| The party computes `mu`, `pk` and `c` itself | A coordinator picks the message, the key or the challenge, and each gives a forgery with nobody corrupt in 3 of 3 runs, and none under all rules <sup>[measured](../code/calc/security/attacks-nilas-signing.py)</sup> |
| All work on seeds, streams, shares, nonces and unopened pads runs in constant time | Timing shows secrets. A pad may show which candidates it drops. Steering, the ledger and all tests read only public values |
| Offers go to known requesters, each at a limited rate that the requester knows, and the host applies the cap on unrevealed nonces in Commit, dropping nothing | The bound grows with the number of shares drawn, and one requester fills the memory: 277 nonces in place of 12 at $`T = 68`$, 300 offers held or shares drawn in place of 8, and 300 offers to unknown requesters in place of 0 <sup>[measured](../code/calc/security/attacks-nilas-keys.py)</sup> |
| The application bounds the span of the dates and tests the first date against its clock | A dropped run waits in memory until the list ends <sup>[measured, 3 of 3 for each test](../code/calc/security/attacks-nilas-keys.py)</sup> |
| A run serves only the authenticated requester of its offer, with its own nonces | Another party burns nonces and budget, and the honest party looks silent in 3 of 3 runs each; a burnt bound nonce holds 2,402 units for good <sup>[measured](../code/calc/security/attacks-nilas-blame.py)</sup> |
| An approval serves one Reveal of one run, and the host files runs and approvals and ties them to certificates as section 5 says | An approval for one key is spent under another, and one that is not spent gives further signatures <sup>[measured, 3 of 3 each](../code/calc/security/attacks-nilas-signing.py)</sup>, or the run of one party replaces that of another <sup>[measured, 3 of 3](../code/calc/security/attacks-nilas-blame.py)</sup> |
| A run starts only at an index that holds the party's identity key | It signs under a certificate that names another identity at that index, in 3 of 3 runs with both tests dropped; either test alone, at Offer or at Finish, stops it <sup>[measured](../code/calc/security/attacks-nilas-keys.py)</sup> |
| Before it accuses a party, the coordinator has replies that are authentic and bound to their request, and has filed each offer under the list and domain for which it was made | A changed bit, a swapped reply or another list accuses an honest party <sup>[measured, 3 of 3 each](../code/calc/security/attacks-nilas-blame.py)</sup> |
| The coordinator tests its pending sessions again before a further Reveal | A Reveal that overtakes an Answer can make an honest party refuse for budget and look silent <sup>[measured, 3 of 3 on a budget of 2,900 units](../code/calc/security/attacks-nilas-blame.py)</sup>; on the rows of Table 1 this needs a challenge of over 498 units at a root near the end of the budget |
| The identity key signs outside the memory of a run, on the statements of the party's own runs alone. They reach it over a link on which nobody else can write, also after a read of a run, and line 5 of Finish is tested there | A read of one run gives the identity key <sup>[measured, a forgery under a new key in 3 of 3 runs](../code/calc/security/attacks-nilas-keys.py)</sup>, or whoever writes to the link gets a vouch on any key |
| A signer that also verifies checks the whole certificate | Its own vouch does not certify a key, and the coordinator may have played all other signers <sup>[measured, 3 of 3 with nobody corrupt](../code/calc/security/attacks-nilas-keys.py)</sup> |
| All $`T`$ requests of a round hold the same bytes, a resend repeats them, and a coordinator that loses its state starts on new offers | An honest party that bound other bytes is accused or looks silent <sup>[measured, named in two plays and silent in two, 3 of 3 each](../code/calc/security/attacks-nilas-blame.py)</sup> |
| A salt is uniform, new for each key and each session, and drawn after all $`T`$ bodies are in hand | No hash holds a body, so cheaters who know the rotations align their noise and fail sessions unidentified. With $`T - 1`$ cheaters who know salt and message at Commit, every session fails from $`T = 5`$ on (100 of 100 at $`T = 5`$ and 17), and about 7 and 13 percent at $`T = 3`$ and 4 (90 and 164 of 1,200, against 10 and 4 without this knowledge); with the salt, signer set and terms of the key known at Offer, 100 of 100 at $`T = 17`$, 195 of 200 at $`T = 9`$ and 44 of 200 at $`T = 5`$, against 4, 4 and 0 <sup>[measured](../code/calc/security/attacks-nilas-blame.py)</sup>. A salt of sessions known while the message is not gives nothing (0 and 1 of 100) |
| A party erases a run at its last date, once no nonce can pass for budget or after an abort that ends the run, and an unopened offer after a time that parties and coordinators share. A key that is retired or dropped stays until its last date | A later read of memory signs under the key until its last date, and for good toward verifiers that replay old dates <sup>[measured, a forgery in 3 of 3 each, beside <i>T</i> − 1 corrupt for runs and with nobody corrupt for offers](../code/calc/security/attacks-nilas-keys.py)</sup> |

## 8. Sizes and test vectors

**Table 3.** Bytes, with identity keys in ML-DSA-65 and terms with no free bytes <sup>[computed](../code/calc/short-keys/nilas_sizes.py)</sup>. A session is one Commit, one Reveal and one Answer. The context, the message, the request for an offer and the names of runs, offers and nonces are not counted.

| $`T`$ of $`N`$ | new key: a party sends; receives | session: sends; receives | list | certificate |
|-|-|-|-|-|
| 2 of 3 | 7,837; 4,691 | 4,720; 1,985 | 5,867 | 8,590 |
| 3 of 5 | 7,837; 4,804 | 4,720; 2,097 | 9,771 | 11,900 |
| 7 of 10 | 7,837; 5,256 | 5,104; 2,929 | 19,531 | 25,140 |
| 17 of 25 | 7,837; 6,386 | 5,104; 4,049 | 48,811 | 58,240 |
| 67 of 100 | 7,837; 12,036 | 5,136; 9,841 | 195,211 | 223,740 |

**Table 4.** What a key serves, by simulation with ideal hashes <sup>computed</sup> ([lives](../code/calc/short-keys/lives.py), [failures](../code/calc/short-keys/failures.py)). The last column is the best strategy that we found for $`T - 1`$ signers who stay inside the test. The proved bound on this rate is 64 to 75 percent <sup>[proof](../proofs/nilas-progress.md#3-failures-that-name-nobody)</sup>. Sampling noise is about 0.1 point for honest rates and 0.2 to 0.4 point for the last column.

| $`T`$ | sessions until the key retires | failed sessions, honest (%) | with cheaters (%) |
|-|-|-|-|
| 3 | 4,460 | 0.3 | 1.1 |
| 5 | 4,460 | 0.1 | 0.9 |
| 9 | 4,460 | 0.6 | 3.7 |
| 17 | 2,220 | 1.0 | 4.4 |
| 33 | 1,060 | 0.6 | 2.9 |
| 67 | 486 | 0.8 | 3.9 |
| 128 | 228 | 0.7 | 3.3 |

Test vectors are in [code/nilas/vectors](../code/nilas/vectors). [A reference implementation in Python](reference/nilas.py), written from this specification alone, recomputes every line that the seeds in that file determine.

**Options not taken.** No byte names a version or an option, so a deployment that takes one of these does so at all parties and under labels of its own. Else `TestResponse` can name an honest party that runs another option <sup>[measured, 2 of 2; none under a label prefix of its own for each form](../code/calc/variants/nilas_options_inputs.py)</sup>. A party could refuse every challenge whose charge passes 640 units at some root, which happens with probability $`10^{-4}`$ <sup>[computed](../code/calc/short-keys/lives.py)</sup>. An open or dropped session would then hold back 640 units in place of 2,402, and the proof carries over with such a challenge set to zero. The coordinator then makes the same test before it forwards the openings, drops such a session, counts it as open and sets nobody aside, since each honest signer refuses it. It replaces the key once only such sessions are open and no Reveal may go, and $`n_o`$ reads 640 in place of 2,402 at hosts and coordinator alike. An Answer that the ledger refuses could also be charged its own `e` in place of the worst case. With 256 offsets in place of 16, nonces can be a fifth wider at no higher rate of failure <sup>[computed](../code/calc/short-keys/failures.py)</sup>, and the budget, which goes with the square of the width, grows by almost half. Such rows need a Table 2 and widths $`b_w`$ and $`b_z`$ of their own, since under the present bounds `TestResponse` names honest parties <sup>[measured, nonces a fifth wider: an honest party named in 1 of 1](../code/calc/variants/nilas_options_inputs.py)</sup>. Against [faults](../security/randomness-faults.md) between commitment and release, a party that keeps its share's image and the committed vector could derive $`c`$ a second time and run TestResponse on its own response before it replies, at one more product by $`\mathbf{A}`$. This stops a passing fault in the product <sup>[measured: a skipped nonce gives the share with no test in 2 of 2, and is refused under it](../code/calc/variants/nilas_options_inputs.py)</sup>. A fault in the ledger, or in a rotation that the test shares, passes, and so does one in a value from which both derivations get $`c`$, which can forge <sup>[measured, 2 of 2 each and none with no fault: a ledger fault spends more than <i>B</i>; a rotation fault lets the reply leave and names an honest party; a chosen fault in `mu`, in `ctilde` or in the map to `c` forges](../code/calc/variants/nilas_options_inputs.py)</sup>. Under a lasting or repeated fault the verdict itself leaks <sup>[measured: under a stuck bit each verdict is one equation modulo 2 on the share](../code/calc/variants/nilas_options_inputs.py)</sup>, so such a party must end the run after a few refusals. A rule that charges only the Reveals with no answer, dropped ones among them, that came before the Reveal being answered is sound too. [Table D of the proof](../proofs/nilas.md#11-inputs-of-the-options-not-taken) lists what each role takes in under these options, and it binds a build of them.

## Appendix: keys in ML-DSA-87

The same algorithms make ML-DSA-87 keys and signatures. Vectors have 7 and 8 polynomials in place of 5 and 6, `ctilde` has 64 bytes, and the constants of FIPS 204 are those of ML-DSA-87, so line 3 of Combine reads 60 signs and 75 ones. `Charge` adds 31 in place of 25, an open Reveal holds back 3,602 units, $`n_o = \lfloor (B - 550)/3602 \rfloor + 1`$, $`L = \lfloor B/60\rfloor`$, the share's first part has weights $`(1, 3)`$, and part 5 of the test takes 157 in place of 147. A key retires at 550 units. The labels and the context of vouches begin with `"nilas-87/"`, lengths follow from the dimensions, and identity keys should be ML-DSA-87 keys too.

**Table 5.** Rows for ML-DSA-87 <sup>[computed](../code/calc/short-keys/other_sets.py)</sup>. A party sends 6.0 to 6.5 kB per session, and a budget covers about 3,800 sessions up to $`T = 17`$, 880 at 67 and 370 at 128. Retiring at 550 units takes about ten of them.

| $`T`$ | $`u_{s_2}`$ | $`u_{y_1}`$ | $`u_{y_2}`$ | $`b_w`$; $`b_z`$ | $`B`$ | $`R`$ | $`z_{\sup}`$; $`z_{\mathrm{poly}}`$ | $`e_{\sup}`$; $`e_{\mathrm{norm}}`$ | $`v_0`$; $`v_s`$ |
|-|-|-|-|-|-|-|-|-|-|
| up to 3 | 1, 2 | 1, 7, 49, 246 | 1, 7, 49, 154 | 9; 16 | 237,800 | 48,923 | 32,715; 76,052 | 54,045; 270,655 | 26,618,615; 820 |
| up to 9 | 1, 2 | 1, 7, 49, 246 | 1, 7, 49, 154 | 10; 16 | 237,800 | 49,466 | 32,715; 76,052 | 32,964; 165,116 | 9,871,419; 820 |
| up to 17 | 1, 2 | 1, 7, 49, 246 | 1, 7, 49, 154 | 11; 16 | 237,800 | 49,940 | 32,715; 76,052 | 25,060; 125,546 | 5,683,938; 820 |
| up to 33 | 1, 2 | 1, 7, 49, 156 | 1, 7, 49, 93 | 11; 16 | 100,800 | 50,527 | 21,474; 49,954 | 18,911; 94,766 | 3,215,361; 820 |
| up to 67 | 1, 1 | 1, 7, 49, 113 | 1, 7, 49, 64 | 12; 15 | 57,400 | 49,889 | 16,321; 38,042 | 12,569; 63,009 | 1,422,186; 328 |
| up to 128 | 1, 1 | 1, 7, 49, 66 | 1, 7, 49, 21 | 12; 15 | 25,400 | 50,535 | 11,168; 26,491 | 9,611; 48,209 | 823,351; 328 |
