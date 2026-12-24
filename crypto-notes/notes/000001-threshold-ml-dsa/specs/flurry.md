# Flurry: specification

Flurry's steps, hash labels, parameter rows and checks are specified in this file. The proofs in [proofs/flurry.md](../proofs/flurry.md), [proofs/adaptive-flurry.md](../proofs/adaptive-flurry.md) and [proofs/resets-short-keys.md](../proofs/resets-short-keys.md) depend on it. The output of Flurry is an ML-DSA-65 key whose leakage budget is fixed. Any $`T`$ or more of the parties that generated the key can sign with it in two rounds, tolerating up to $`T - 1`$ corrupt parties and an untrusted coordinator. The idea is explained in [the page on Flurry](../ideas/test-skipped/flurry.md); [lean/Flurry/Statement.lean](../lean/Flurry/Statement.lean) holds the Lean statement. Material from [Nilas's specification](nilas.md) is assumed here and not restated.

The starting point is a list naming $`N`$ parties and a threshold $`T`$. Key generation is run by the *makers*, a set $`D`$ of at least $`T`$ parties, through the steps Offer, Open and Finish. Afterwards every maker holds a Shamir share of $`\mathbf{s}_1`$ together with its portion of the key's leakage budget, called its *ledger*. After that, any $`S \subseteq D`$ with $`\lvert S \rvert \ge T`$ can sign through Reveal and Answer, drawing on nonces committed beforehand. After a restart, a party recovers its share through Enter and starts with an empty ledger. Other makers can refill that ledger through Give and Take. A verifier first checks either $`T`$ *vouches* (the makers' signatures on the key, section 4) or a root's certificate, which it does once per key, and after that one FIPS 204 signature per message. We use *host* for the machine or program, with its store and all processes on that store, running a party.

## 1. Conventions

Sections 1 to 3 of Nilas's specification apply: words, encodings, lists, terms, base draws, Enc and Dec, and the functions OpenSum, Challenge and Charge, where OpenSum runs over all of $`D`$ or $`S`$ in place of $`T`$ indices. Integers are unsigned. `G(label, x)` takes the customization string `"flurry/" || label`, so the matrix comes from `"flurry/rho"` and not from Nilas's string. A set is written as its size and its rising numbers, one byte each. For a set $`X`$ put $`\nu_X = \lvert X \rvert - T + 1`$. `R5` is a vector of five polynomials modulo $`q`$: 3,680 bytes on the wire, with each value tested below $`q`$, and read like a pad modulo $`q`$ when it is an output of `G`. `K[j]` is the 32-byte key that party $`i`$ shares with party $`j`$, and `K[i]` is its own. For a party $`j`$ of a set, `F[j]`, `a[j]`, `g[j]` and its entries in lists mean the values at $`j`$'s position in that set. The index `p` is itself a position. $`\lambda_{i,S} = \prod_{j \in S, j \ne i} j/(j - i) \bmod q`$.

| Label | Input (bytes) | Output |
|-|-|-|
| `rho` | the deployment's `domain` (32) | `rho` (32) |
| `kem-keys` | `rho`, `ek[1..N]` (1,568 each) | a digest (64) |
| `list` | the encoded list, the digest of `kem-keys` | `lid` (64) |
| `pair-coin` | `seed` (64), `kseed` (64), `lid`, `i`, `n` (1) | 32 bytes |
| `pair-key` | `ss` (32), `lid`, sender, receiver | `K` (32) |
| `store` | the bytes to store | a check value (32) |
| `draw-share` | `seed` (64), `K[i]`, `lid`, `i`, `epoch` (8), `count` (8) | `op` (48), draws of `a1`, then `a2` |
| `share` | `lid`, `i`, `op` | `cm` (64), then a pad modulo $`q`$ |
| `deal` | `K`, `lid`, dealer, receiver, `cm` | `R5` |
| `key` | `lid`, `D`, digests, `salt` (32), `terms` | `kid` (64) |
| `turn` | `kid` | $`\lvert D \rvert`$ exponents `a` |
| `agree` | `K`, `kid`, sender, receiver, `sum` (4,416) | a tag (32) |
| `keep` | `K[i]`, `i`, `stmt`, digests, `share` | a tag (32) |
| `draw-nonce` | `seed` (64), `K[i]`, `kid`, `life` (64), `made` (8) | `op` (48), draws of `y1`, then `y2` |
| `nonce` | `kid`, `i`, `op` | `cm` (64), then a pad modulo $`2^{b_w}`$ |
| `spin` | `kid`, `mu`, `S`, digests, `salt` | $`\lvert S \rvert`$ exponents `g` |
| `bind` | `bw` (1), `rq`, `ctilde` (48) | `bd` (64) |
| `mask` | `K`, `kid`, `bd`, lower index, higher index | `R5` |
| `invite` | `seed` (64), `K[i]`, `kid`, `i`, `epoch`, `count`, `salt` (32) | `inv` (64) |
| `gift` | `K`, `kid`, giver, taker, `inv`, amount (8) | a tag (32) |

In the gated form of Section 9, `lab` (64) stands between `life` and `made` in `draw-nonce`, and between `i` and `op` in `nonce`. The gated form adds five labels.

| Label | Input (bytes) | Output |
|-|-|-|
| `label` | `kid`, the request of Commit | `lab` (64) |
| `cover` | `K`, `lab`, lower index, higher index | six polynomials modulo $`q`$ |
| `content` | `rq` | `cd` (64) |
| `gate` | `K`, `cd`, lower index, higher index | $`48 \lvert S \rvert`$ bytes |
| `confirm` | `K`, `cd`, sender, receiver | a tag (32) |

- **List:** Nilas's list, together with one ML-KEM-1024 key `ek[j]` for each index. Makers must obtain both from a trusted source, and verifiers must obtain the list and the digest of `kem-keys` from one. The source must check the length of each key before concatenating them, since a key of double length next to an empty one at an honest party's place [gives one holder two places](../code/calc/security/attacks-flurry-pairs.py). No encoded list is paired twice. A new pairing takes a new `not_after`, since otherwise a retired KEM key would bring back the old `lid`, on which its recorded claim passes. For this rule a list counts as paired once the source has handed it out with KEM keys, even to a single party and even if no Pair has run. No protocol step performs these checks, and the theorems take the places as fixed when the list is written. A list in which an identity key appears twice must be refused by all. The source refuses a [blank](definitions.md#blank-keys) identity key or KEM key, and no party or verifier counts a signature under one or encapsulates to one. A place is corrupt if its identity key is not the own key of an honest party, [if its pair keys are read, including in a waiting state](../code/calc/security/attacks-flurry-pairs.py), or if the seed or the decapsulation key of its KEM key is read, including after the key was retired. The bound $`T - 1`$ counts all places of the list, makers or not, since offers deal to all $`N`$ places. A false `ek[j]` at a place whose identity key is honest stops the list: that party refuses Claim and Pair, and no honest party joins without its signature (section 3).
- **Several lists.** A KEM key should serve one list, and it may serve several Flurry lists. A pair key hashes the ML-KEM shared secret with the list and both places. A ciphertext that corrupt places sign again on a second list therefore yields an unrelated key there, and the pair keys stored for one list reveal nothing about another. The seed of the KEM key is common to these lists. [It opens the recorded ciphertexts of every list that names the key](../code/calc/security/attacks-flurry-pairs.py), so reading it makes the party corrupt on all of them, and erasure protects a retired list only once both this seed and the decapsulation key are gone. [A KEM key that has ever served a build or a design that stores or reveals `ss` must serve no list](../code/calc/security/attacks-flurry-pairs.py). [Reading an identity key likewise makes the party corrupt on every list that names it](../code/calc/security/attacks-flurry-pairs.py). [A key kept hidden in a module counts as read](../code/calc/security/attacks-flurry-pairs.py) once a corrupt host can make it do any of the following: sign anything, under any context, other than vouches and pair messages that begin with the `lid` of its own list; return `ss`; or hash `ss` with the `lid` of another list. Such a module must run only complete Joins, one for the list of the corrupt host. If it reveals the keys of $`J`$ further Joins, the bound gains $`J Q_h 2^{-256}`$ for $`Q_h`$ hash calls. The proof also counts a party whose source of seeds is read as corrupt on all its lists, although the draws are [hedged](../proofs/resets-short-keys.md#6-flurry-the-theorems). On paper it covers a party on several lists, including when its pair keys for some of them are read. For a plain key, the parties that are read on its own list must be fixed when the list is first written, while reads of pair keys alone on other lists may come at any time ([Theorem A](../proofs/flurry.md#1-model) for classical hash queries, [Theorem 4 on late reads](../proofs/flurry-adaptive-steps.md#3-late-reads-on-other-lists-against-quantum-queries) for quantum ones). For a gated key all reads may come at any time. Lean covers plain keys on one list under static corruption, with true KEM keys at honest places.
- **Statement:** `stmt = lid || D || kid || pk || terms`, signed under the context `"flurry/vouch"`.
- **Certificate:** `D || kid || pk || terms`, then $`T`$ rising party numbers of $`D`$ with no size byte, then their $`T`$ vouches.
- **Pair message:** `lid || sender || receiver || ct`, or the *claim* `lid || sender`, signed under the context `"flurry/pair"`.
- **Layouts.** Lists of entries (ciphertext with signature, padded points, openings, tags, gifts) run by rising index and have no count byte. A gift is `j || amt || tag`, 41 bytes. An `R5` enters a hash, and a response the wire, reduced to $`[0, q)`$ at 23 bits. An output of polynomials modulo $`q`$ with no digest starts at byte 0. Arguments after a first semicolon are the coordinator's request, and those after a second come from the party's application, which must get `ctx` and `M` from the coordinator or elsewhere. The list and index of Claim and Pair are the party's own. All arguments of Join, Open, Finish, Enter and the gated Commit are the request.

## 2. Parameters

A key takes the first row with $`\lvert D \rvert \le D_{\max}`$, in all its sessions. *Pieces*, the short parts that each maker knows, have the weights $`u_{s_1} = (1, 7)`$ and $`u_{s_2} = (1, 3)`$ in all rows, since offers are drawn before $`D`$ is known. The *peak* is $`P = 640`$.

**Table 1.** Rows. $`B`$ is the budget and $`R`$ the radius of steering. The last column gives the deviations that a piece keeps after the budget is spent, rounded down.<sup>[computed](../code/calc/short-keys/rows.py)</sup>

| $`D_{\max}`$ | $`u_{y_1}`$ | $`u_{y_2}`$ | $`b_w`$ | $`B`$ | $`R`$ | posterior |
|-|-|-|-|-|-|-|
| 3 | 1, 7, 49, 346, 2446 | 1, 7, 49, 346, 449 | 11 | 1,441,100 | 50,205 | 25.2; 6.0 |
| 5 | 1, 7, 49, 346, 2446 | 1, 7, 49, 346, 262 | 11 | 849,300 | 50,212 | 32.0; 6.0 |
| 10 | 1, 7, 49, 346, 2446 | 1, 7, 49, 297 | 11 | 403,500 | 50,189 | 43.6; 6.0 |
| 16 | 1, 7, 49, 346, 2119 | 1, 7, 49, 239 | 12 | 265,100 | 50,174 | 45.9; 6.0 |
| 25 | 1, 7, 49, 346, 1682 | 1, 7, 49, 186 | 12 | 164,900 | 50,142 | 46.4; 6.0 |
| 40 | 1, 7, 49, 346, 1312 | 1, 7, 49, 141 | 12 | 99,400 | 50,202 | 47.0; 6.0 |
| 64 | 1, 7, 49, 346, 1014 | 1, 7, 49, 110 | 13 | 64,700 | 50,190 | 46.3; 6.0 |
| 100 | 1, 7, 49, 346, 783 | 1, 7, 49, 80 | 13 | 39,300 | 50,102 | 47.2; 6.0 |
| 128 | 1, 7, 49, 346, 672 | 1, 7, 49, 65 | 13 | 29,700 | 50,083 | 47.7; 6.0 |

The second nonce width falls as $`1/\sqrt{D_{\max}}`$, so that the gap of a session with all makers mostly stays within ML-DSA-65's limit of $`\omega = 55`$ hints. The first width is sized for the bound on $`\mathbf{z}`$ and is capped for up to 10 makers. With fresh ledgers, a set of exactly $`T`$ signers can open a session only if $`B/\nu_D \ge P`$. This fails for $`T \le 39`$ at 100 makers and for $`T \le 82`$ at 128, where more than $`T`$ parties must sign. For $`2T \le \lvert D \rvert + 1`$, gifts can lift this limit. Each of the $`T`$ signers enters the key again, takes its old ledger, and takes $`B/(T \nu_D)`$ from each other maker. It then holds $`B/T`$, which reaches $`P`$ for all such $`T`$ at 100 makers and for $`T \le 46`$ at 128.

## 3. Pair keys

Claim may be repeated, and Pair and Join each pass once per place of a list. On disk a party keeps its identity key and the keys `K[1..N]`. Its ML-KEM-1024 key comes from the FIPS 203 seed `kseed = d || z`, 64 fresh bytes, preferably drawn anew for each list, and may be erased after the last Join that needs it. A process forms `lid` from its domain, list and KEM keys, and aborts unless it equals the stored value and the list holds its identity key at index $`i`$. Each process starts with a number `epoch` that differs at every start, such as the time, and a single `count` numbers its Offers and Enters from 0, refused Enters included. A party that waits for Join stores its state in a form that cannot load as finished keys. All other states live in the memory of one process, and each is bound to its matrix, list and party. A step consumes the state that it acts on, which is gone afterwards even if the step aborts, unless the text says that it is kept.

```text
Claim(list, i; lid0):                            for i > 1;  no state;  reply: claim[i]
 1. abort unless the list holds the party's identity key and the KEM key of kseed at index i,
    each ek[j] passes the input check of FIPS 203, and no identity key or ek[j] stands twice or is blank
 2. abort unless lid0 = lid;  claim[i] signs lid || i, hedged

Pair(list, i; claim[j] for j > i):               reply: (ct[j], sig[j]) for j > i
 1. line 1 of Claim;  abort unless each claim[j] passes under the identity key at index j
 2. seed <- 64 fresh bytes;  coin(n) = G(pair-coin, seed || kseed || lid || i || n);  K[i] = coin(0)
 3. for j > i: (ss, ct[j]) = ML-KEM.Encaps_internal(ek[j], coin(j));
               K[j] = G(pair-key, ss || lid || i || j);  erase ss;
               sig[j] signs the pair message, with the randomness coin(127 + j)

Join((ct[j], sig[j]) for j < i):                 no reply
 1. abort unless the list holds the KEM key of kseed at index i,
    each sig[j] passes under the identity key at index j, and the ct[j] differ
 2. for j < i: ss = ML-KEM.Decaps(dk, ct[j]);  K[j] = G(pair-key, ss || lid || j || i);  erase ss;
    then store x || G(store, x) for x = lid || i || K[1..N]
```

A party thus joins only on a signature of every other place on `lid` and that place, which an honest party gives only after line 1 of Claim. It encapsulates to a key only on the claim of that key's place, so a key whose owner claims one list receives at most $`N - 1`$ ciphertexts at the owner's place. Each step derives the KEM key from `kseed`, or reads it from its module, and compares all its bytes. **The steps receive only the seed that the party set aside for this list.** A host that looks the seed up by the listed key lets a list bring back a retired key.

The state of Pair is kept through an aborted Join. It is stored in the same form with `x = 0 || lid || i || K[1..N]`, where keys not yet set are zero, in one write together with the reply and the record that Pair has passed on this `lid`, before the reply is sent. Otherwise a crash leads to a second Pair, and [two honest parties hold unequal keys permanently](../code/calc/security/attacks-flurry-pairs.py); if only the record is kept, the place is lost and the list stops. The reply is public and is kept after Join, since higher places may still need it. It is sent again only on a request that holds claims of all $`N - i`$ higher places, each passing on its `lid`, and, since no check value covers it, only if its length and signatures pass; otherwise [a request for another list, or damage, names its honest sender](../code/calc/security/attacks-flurry-pairs.py). The seed is stored with `x = kseed`, since an erased or torn seed gives a key that others know. This store names no list. Each store is one atomic write, and each load checks its length, its check value and, for pair keys, `lid`. The check value detects damage; it does not stop someone who can write to the disk. Join may also check and decapsulate entry by entry, since a refused Join reveals nothing, though its keys may remain in the waiting state; a Join that passes sets all keys anew. A ciphertext that appears twice would give two unrelated keys, since the hash names the sender, so the check that the `ct[j]` differ is a second guard, which the Lean proof uses. Anyone who can write to a store of secrets counts as corrupting its party, since [a false store can load and blind writes with loads read it](../code/calc/security/attacks-flurry-pairs.py), [also under a tag](definitions.md). On the crates of other designs, blind writes with loads read stored keys at all 64 of 64 places [in the built crates](../code/experiments/attacks-general/variants/stores-built-crates.out), [when a host loads again after a refusal](../code/experiments/attacks-general/tests/stores_crates.rs). No one else may therefore write to it.

The set-up needs all parties, so [a party that stays silent, signs falsely or copies a ciphertext requires a new list](../code/calc/security/attacks-flurry-pairs.py). Claims and replies to Pair are public, and the true reply of place $`N`$ to Pair is empty. An honest coordinator may name a party for a false signature in them if replies are authenticated and bound to their requests, so that [no late reply on a replaced list counts](../code/calc/security/attacks-flurry-pairs.py), and if it forwards only claims that it has checked. A ciphertext that appears twice names nobody, and neither does silence, since the silent party may have found a false key at its place. Old claims and replies remain valid on the old `lid`. A party therefore keeps a record of each `lid` on which Pair or Join has passed, until the last date of the list and, since these steps read no clock, for as long as it or its module holds the seed or the `dk` of its KEM key there, and runs none of these steps on a list that is replaced. **A list that is replaced before all parties have joined is abandoned.** This decision comes from the list source and never from a request. Join has no reply, so the source counts a party as joined only on that party's own authenticated statement, which names `lid` and follows the write of Join. The statement comes on a link to which only the host's Join writes, or it is `lid || i` signed under a context of its own, under which the identity key signs nothing else. A signature under a context that applications can use does not serve, since an adversary can have such strings signed. [The game](../proofs/flurry.md#1-model) reserves only the contexts of vouches and pair messages, so no theorem covers this statement, and a key kept hidden in a module (section 1) uses the link. A claim is not such a statement, and a statement that is withheld or lost counts as silence. Keys made before the source holds all these statements can thus be lost with the list. Each party erases its waiting state or its finished keys, and its seed and `dk` unless another list needs them, and serves no key on the list. Verifiers drop its digest, and the hosts of a root [retire the list](nilas-root.md#4-what-an-implementation-must-ensure). [Otherwise a later read of the seed of a place that only claimed gives one more corrupt place](../code/calc/security/attacks-flurry-pairs.py): a forgery in 3 of 3 plays, and in none once the seed is erased or the verifier drops the list before it accepts the key<sup>measured</sup>. Dropping the list does not revoke a key that a verifier has already accepted or that holds a root's credential. For such a key only erasure helps, so where another list keeps the seed, this read still makes the place corrupt<sup>sketch</sup>. A module that hides Encaps_internal from its caller also serves, using ML-KEM.Encaps with its own coins, and the keys `K[j]` then [rest on the module's randomness source alone](../code/calc/security/attacks-flurry-pairs.py). If it also hides `kseed`, another long-term secret of 64 bytes, stored like the seed, replaces it in `pair-coin`.

## 4. Key generation

The *free places* of $`i`$ are $`i, i+1, \dots, i+T-2`$, counted round $`1, \dots, N`$.

```text
Offer():                                         reply: cm || body || e[j] at places not free
 1. seed <- 64 fresh bytes;  st = G(draw-share, seed || K[i] || lid || i || epoch || count);  count += 1
 2. op = st[0..48);  a1 = Draw(st, u_s1, 5);  a2 = Draw(st, u_s2, 6)
 3. (cm, pad) = G(share, lid || i || op);  body = A a1 + a2 + pad mod q
 4. for j = 1..N: u[j] = G(deal, K[j] || lid || i || j || cm)
 5. f = the polynomial of degree < T with f(0) = a1 and f(j) = u[j] at the free places
 6. e[j] = f(j) - u[j] at the other places;  keep (op, cm) and erase the rest

Open(D || F || salt || sum || lid || terms):     reply: op || agree[j] for j in D, j != i
 1. abort unless D rises within 1..N, |D| >= T, D[p] = i for some p, F[p] = cm,
    sum is below q, lid is the party's own, terms fit the list, and the application accepts D and terms
 2. kid = G(key, lid || D || F || salt || terms);  keep (D, F, sum, terms, kid), life = cm, made = 0
 3. agree[j] = G(agree, K[j] || kid || i || j || sum)

Finish(ops || tags || e):                        reply: vouch || keep
 1. a = G(turn, kid);  t = OpenSum(share, lid, D, F, ops, a, sum)
 2. abort unless tags[j] = G(agree, K[j] || kid || j || i || sum) for all j in D, j != i
 3. (t1, t0) = Power2Round(t);  pk = pkEncode(rho, t1)
 4. share = e + sum over j in D of X^a[j] G(deal, K[j] || lid || j || i || F[j])
 5. vouch = ML-DSA.Sign(identity key, stmt, ctx = "flurry/vouch"), hedged
 6. keep = G(keep, K[i] || i || stmt || F || share)
 7. the key holds (D, kid, pk, terms, share, life, made) and ledger[0..127] = floor(2^32 B / nu_D)
```

The coordinator chooses $`D`$ and one offer of each maker, draws `salt`, derives `kid` and `a`, and sends the digests `F` together with `sum = X^a[j] body[j]` summed over $`D`$. For Finish at $`i`$ it forwards all openings, the tags addressed to $`i`$, and `e = X^a[j] e_j[i]` summed over the makers $`j`$ for which $`i`$ is not a free place. It keeps `F`, `e` and `keep` for restarts. Nobody checks sums or dealings: false ones spoil signatures and reveal nothing. [A single false dealing can spoil any signing set under this key](../code/calc/security/attacks-flurry-keys.py), including sets without the cheater, and the cheater may repair the sessions that it joins. One corrupt maker therefore retains a veto, failures require a new key, and their pattern identifies no cheater. An honest coordinator may name a maker for a false opening or vouch, or for a malformed reply that is not empty, if replies are authenticated and bound to their requests and if it knows that the maker holds its list and domain ([runs](../code/calc/security/attacks-flurry-keys.py); [on another list](../code/calc/security/attacks-flurry-pairs.py)), which the requests for offers and Open name. Unlike in Nilas, a host may report a refusal or a loss as an empty reply, which names nobody and does not count as a first reply. The certificate needs $`T`$ replies to Finish, and further replies that are empty or false do not prevent it. A false vouch that arrives late names nobody, since it may belong to an earlier key. [A failed tag identifies no cheater](../code/calc/security/attacks-flurry-keys.py), since either its sender or its receiver may be lying.

## 5. Signing

A key stays through the steps of this section, the next and section 9, and an opened offer stays through Commit of either form. Terms whose first free byte is 1 make a key gated (section 9). The Commit of this section must refuse such a key, and a build without section 9 must refuse such terms at Open and at Enter.

```text
Commit():                    any time after Open;  reply: cm || body (64 + 192 bw bytes)
 1. seed <- 64 fresh bytes;  st = G(draw-nonce, seed || K[i] || kid || life || made);  made += 1
 2. op = st[0..48);  y1 = Draw(st, u_y1, 5);  y2 = Draw(st, u_y2, 6)
 3. (cm, pad) = G(nonce, kid || i || op);  body = Enc(A y1 + y2) + pad mod 2^bw
 4. keep the nonce (y1, op, cm, kid, life); erase seed, st, y2, pad and each value formed on the way to body that is not kept

Reveal(key, nonce; S || F || salt || sum; ctx, M):   reply: op (48 bytes)
 1. abort unless i made the nonce under kid and life, S rises within D, |S| >= T, S[p] = i,
    F[p] = cm, |ctx| <= 255, and the application approves (ctx, M)
 2. res = ceil(2^32 P / nu_S^2);  abort unless ledger[j] >= res for all j;  ledger -= res
 3. mu = H(H(pk, 64) || 0 || |ctx| || ctx || M, 64)
 4. keep the bound nonce (y1, p, res, life, rq), rq = kid || mu || S || F || salt || sum

Answer(key, bound nonce; ops):                   reply: z (3,680 bytes)
 1. abort unless i made the nonce under kid and life;  g = G(spin, kid || mu || S || F || salt)
 2. w = Dec(OpenSum(nonce, kid, S, F, ops, g, sum))      # at an abort res stays spent
 3. (kappa, w1, ctilde, c) = Challenge(w, mu);  e = Charge(c)
 4. if e[j] > 2^32 P for some j: ledger += res;  abort   # the peak test
 5. ledger[j] += res - ceil(e[j] / nu_S^2) for all j
 6. bd = G(bind, bw || rq || ctilde)
 7. m[j] = G(mask, K[j] || kid || bd || min(i,j) || max(i,j)) for j in S, j != i
 8. z = X^g[p] y1 + c lambda(i,S) share + (sum of m[j], j > i) - (sum of m[j], j < i) mod q
```

The coordinator acts as in Nilas, except that its copies of the ledgers (section 6) and the caps of section 8 replace Nilas's rules on its ledger, $`L`$ and $`n_o`$. It sends a Reveal only if its copy of each signer's ledger covers the reserve, and a Reveal that is not sent together with Finish only once it holds the vouch of each signer, not of all makers. It forwards the openings even when the peak test will fail, so that the reserves are returned. It adds the responses modulo $`q`$, adds $`(X^\kappa, 0, 0, 0, 0)`$, centres the result and runs steps 2 and 3 of Combine. A failed session identifies no cheater except the sender of a false opening or of a malformed reply that is not empty, under the conditions of section 4, and the coordinator starts again with fresh nonces, possibly with another set. Unlike in Nilas, a cheater can make an honest party refuse, by a false tag for Finish, Take or the slow path. A coordinator that sets aside each silent party, as in Nilas, therefore [can lose all honest parties to one cheater](../code/calc/security/attacks-flurry-signing.py). A Commit may be sent with the reply to Open, Enter or Answer, and Finish may be sent with the first Reveal, in this order and with a reply for each step, as in Nilas. A signature thus takes two rounds, and, with offers prepared in advance, the first signature under a new key takes three. Sessions may overlap, and each open session holds its reserve. An approval is given to one key state, so it names the key, and it covers one Reveal or one Give. A host files states and approvals by the `lid`, `kid` and `life` that the state holds, never by `pk` or by a name that the coordinator reports, and Enter replaces no state. A host associates a state with a certificate only if the certificate passes on the state's own list and its fields, with that `lid`, give the state's `stmt`, and with a root's credential only as [the root's tables](../proofs/nilas-root.md#7-tables-of-inputs) specify. The host binds the approval of a gift to the `inv` of the request that the application read.

## 6. Restart

```text
Enter(D || kid || pk || terms || F || e || keep || salt):   reply: inv (64 bytes)
 0. take count as n;  count += 1
 1. abort unless D rises within 1..N, |D| >= T, i is in D, and the application accepts these terms
 2. a = G(turn, kid);  form share as in Finish;  abort unless keep = G(keep, K[i] || i || stmt || F || share)
 3. seed <- 64 fresh bytes;  inv = G(invite, seed || K[i] || kid || i || epoch || n || salt)
 4. the key holds (D, kid, pk, terms, share, inv), life = inv, made = 0 and ledger = 0; it never vouches

Give(key of j; i || inv || amt):                 reply: tag (32 bytes)
 1. abort unless i is in D, amt < 2^56, the application approves (i, amt),
    and ledger[r] >= amt for all r;  ledger -= amt
 2. tag = G(gift, K || kid || j || i || inv || amt), K the key that j holds for i

Take(key of i; inv || entries (j, amt[j], tag[j])):   no reply
 1. abort unless the key holds this inv, there is an entry, the givers rise within D
    and each amt[j] < 2^56;  then take inv from the key
 2. keep the entries with tag[j] = G(gift, K[j] || kid || j || i || inv || amt[j])
 3. add to each ledger value the kept amount of i, if any, and the other kept amounts
    less the T - 1 largest of them
```

With $`j = i`$, an old process hands its ledger to its successor without a gift being dropped. A gift is a single amount, at most the smallest of the 128 ledger values, so each handover loses their spread. Gifts from others count only from $`T`$ givers on, and $`g`$ equal gifts yield $`g - T + 1`$ of them. Under a key with exactly $`T`$ makers, [a crash therefore ends the key](../code/calc/security/attacks-flurry-budget.py), as in Nilas. A session that is revealed but not answered keeps its reserve, [the price of 13 sessions](../code/calc/security/attacks-flurry-budget.py). Take has no reply, so a false gift [shows only as a later refusal by its honest taker](../code/calc/security/attacks-flurry-signing.py). A coordinator whose copy of a ledger lies above the true one starts sessions that this party refuses. It therefore empties a copy at Enter, and lowers its copy of each other giver when it sends Give, whether or not a tag comes back. A party's gift to itself lowers no copy. The coordinator reads the amount of that gift from its copy of the giving state before Enter empties it, and may ask again for less, since that copy can lie above the ledger. It first repeats the request to the giving state, whose host can serve it from its cache, since a loss can look like a refusal and Take admits only one gift per giver. A gift whose tag stays lost is wasted. The coordinator credits a refund once, on the challenge of the same session and not across an Enter, and credits gifts once, for the `inv` of the last Enter. A copy can still lie above its ledger after a lost or late Answer or Take, an Answer on another context or message, false gift tags, a Give on the `inv` of an earlier Enter, or a Give that reaches other makers or a giver that has entered again. A Give therefore goes only to the givers that were counted, and ends at the next Enter of giver or taker. Gifts that applications refuse lower the copies but not the ledgers, so the coordinator caps the gifts that it requests for one taker. It keeps the first `keep` of a maker that follows a valid vouch. No vouch covers `keep`, so one altered in transit [bars its maker from Enter permanently](../code/calc/security/attacks-flurry-budget.py). An empty or old Take changes nothing. But `inv` is public, and [a Take that names it burns it even with false tags](../code/calc/security/attacks-flurry-budget.py), so a host forwards only the Take of the state's requester. The coordinator draws a new `salt` for each Enter. Only the coordinator keeps `F`, `e` and `keep`, and states serve only their requester, so a key ends with its coordinator, and a new coordinator makes a new key.

## 7. Verification

```text
CheckCertificate(list, certificate):
 1. lid = G(list, list || digest of kem-keys);  abort unless the identity keys differ,
    D rises within 1..N and |D| >= T
 2. abort unless the length is exact, the T vouching indices rise within D
    and each vouch passes on stmt, under an identity key that is not blank (section 1)
 3. abort unless terms fit the list;  return (pk, terms)
```

Each message is then checked as in Nilas: `not_before <= now <= not_after`, and ML-DSA.Verify under `pk`. Under a root, [the approver](nilas-root.md) runs CheckCertificate and its policy before it approves the certificate string. If the root serves more than one list, a verifier must also compare `lid`, or [a key of another list passes](../code/calc/security/attacks-flurry-pairs.py).

## 8. What each check protects

| Rule | Without it |
|-|-|
| The digest of `kem-keys` covers `rho` | [makers under two domains finish on one name with two public keys, and one share answers under two matrices](../code/calc/security/attacks-flurry-pairs.py) |
| No identity key or KEM key stands twice on a list or is [blank](definitions.md#blank-keys) | [one holder fills several places](../code/calc/security/attacks-flurry-pairs.py), and fewer than $`T`$ holders vouch or hold $`T`$ points |
| Pair messages are signed | [the network plants its own key at one end, which beside two corrupt makers gives a forgery; a coordinator that plants it reads that party's share and strips its masks with no corrupt place](../code/calc/security/attacks-flurry-pairs.py) |
| Pair tests the claims of all higher places | [a false KEM key beside an honest identity key makes one more corrupt place](../code/calc/security/attacks-flurry-pairs.py), and no lower place notices it |
| A store ends with a check value | [a torn write leaves keys of zeros](../code/calc/security/attacks-flurry-pairs.py), and the adversary plays the parties that share them |
| A pair key [hashes the list](../code/calc/short-keys/flurry_checks.py) and both places | [a ciphertext that is signed again on a second list puts a key of the first list on the disk for the second](../code/calc/security/attacks-flurry-pairs.py) |
| Each hash under a key of two parties names both, and the list or the key | [a tag returns to its sender as the tag of its peer, or counts under another key](../code/calc/security/attacks-flurry-keys.py) |
| An offer opens once, after digests and sum are fixed | [a late vector cancels the honest piece](../code/calc/security/attacks-flurry-keys.py) |
| Finish tests the agreement tags | [one piece enters many keys, and their budgets add](../code/calc/security/attacks-flurry-keys.py) |
| A ledger starts at $`B/\nu_D`$ | [the budget is passed](../code/calc/security/attacks-flurry-budget.py) [nearly ν<sub><i>D</i></sub> times](../code/calc/short-keys/flurry_checks.py), [on the rule of the ledger alone](../code/calc/security/randomness-flurry-ledgers.py) and [in the model of ledgers](../code/calc/short-keys/flurry_lemmas.py) |
| The charge is $`1/\nu_S^2`$, for the set that signs | [small sets that pay the rate of <i>D</i>](../code/calc/security/attacks-flurry-budget.py) [pass the budget nearly ν<sub><i>D</i></sub><sup>2</sup> times](../code/calc/short-keys/flurry_checks.py), [on the rule of the ledger alone](../code/calc/security/randomness-flurry-ledgers.py) and [in the model of ledgers](../code/calc/short-keys/flurry_lemmas.py) |
| $`S \subseteq D`$ | [corrupt parties that are no makers hold shares too](../code/calc/security/attacks-flurry-budget.py), and [each maker spends the budget beside them](../code/calc/short-keys/flurry_checks.py) |
| $`\lvert S \rvert \ge T`$ | a response holds $`c \mathbf{s}_1`$ times a public fraction, whose denominator $`d`$ shows $`\mathbf{s}_1`$ modulo $`d`$: [at 7 of 10 four sessions give the key and a forgery](../code/calc/security/attacks-flurry-signing.py)<sup>measured</sup>, and the moduli cover $`\mathbf{s}_1`$ for 49 of the 210 sets of corrupt places<sup>[computed](../code/calc/security/attacks-flurry-signing.py)</sup>; [at 3 of 5 they give <b>s</b><sub>1</sub> modulo 20 at most, and no forgery](../code/calc/short-keys/flurry_checks.py) |
| The reserve is paid at Reveal and covers each challenge that passes the peak test | [an opened nonce is answered later with no budget behind it](../code/calc/security/attacks-flurry-budget.py), and [the ledger falls below zero](../code/calc/short-keys/flurry_checks.py) [in the model of ledgers](../code/calc/short-keys/flurry_lemmas.py) |
| A nonce binds once and is taken before Answer computes | [a nonce that binds twice meets two challenges, which give the share, the key and a forgery](../code/calc/security/attacks-flurry-signing.py), in 3 of 3 plays; [a nonce that Answer does not take first is answered again with the same response and earns its refund again](../code/calc/security/attacks-flurry-budget.py), so [the ledger grows](../code/calc/short-keys/flurry_checks.py) and the budget is passed: 3.0 $`B`$ at $`B = 9{,}000`$, after 100 more Answers and 500 sessions |
| Masks are keyed on the whole request and on $`\tilde{c}`$ | without the request, responses to two requests combine, and [four pairs give the key and a forgery at 7 of 10](../code/calc/security/attacks-flurry-signing.py) (the moduli suffice for 68 of the 210 sets of corrupt places); without the sum in it, [a signature passes with no complete request](../code/calc/short-keys/flurry_checks.py); without $`\tilde{c}`$, no gain among equal builds, and [a forgery from four sessions](../code/calc/security/attacks-flurry-signing.py) where one build hashes another $`\mathbf{w}_1`$, at 17 of 25 and at 3 of 13 |
| Enter starts at zero, and Take drops the $`T - 1`$ largest gifts | [restarts or false gifts](../code/calc/security/attacks-flurry-budget.py) [raise the budget](../code/calc/short-keys/flurry_checks.py) [in the model of ledgers](../code/calc/short-keys/flurry_lemmas.py) |
| The tag `keep` names statement and digests | [Enter accepts a false key, plain terms for a gated key, or the share of another key under a new name](../code/calc/security/attacks-flurry-keys.py); the digests matter only where the tag leaves out the share too |

An implementation must also:

- run the steps on one key one at a time;
- give each step fresh secret bytes, and erase them and the secrets of ML-KEM after the step;
- give each process a new epoch, and never store, copy or resume the memory of a process;
- keep stored pair keys, a stored waiting Pair state and the KEM seed as secret as the identity key and protected from modification;
- give Claim and Pair only the KEM seed that was set aside for the list, and never a retired one;
- let at most one Pair and one Join ever pass for its place on a list, and remove the waiting state in the atomic write of Join;
- form a check value only on a seed that was just drawn and on keys that Pair or Join has set or that a load has passed;
- limit the rate of Offers and of Joins.

The KEM key must decapsulate only in Join, since any use that reveals a decapsulated secret [gives away pair keys, and beside two corrupt places a forgery](../code/calc/security/attacks-flurry-pairs.py), in 3 of 3 plays. An identity key must sign nothing else under the contexts of vouches and pair messages, from its first use, and must not serve an interface that takes `mu` or a formatted message from outside: [a vouch, a claim or a message representative signed from outside each gives a forgery](../code/calc/security/attacks-flurry-pairs.py), in 3 of 3 plays. A signer outside the process signs a pair message only as formed by a Claim or Pair whose line 1 has passed, and never writes its `lid`. A build whose Pair does not test claims shares no list with one that does, and pair keys that such a build made must be neither stored nor loaded.

Nilas's rules on refusals (except for the empty reply that section 4 above allows), on accusations, on the check of list and domain at a request for an offer, on equal requests in a round (except for the parts addressed to one party), on lost replies, on serving only the authenticated requester, on keeping nonces with their key, on bounding the dates and on erasing states that have ended apply here too (its sections 4, 5 and 7): without them, [a Give that runs again on a second approval makes the giver pay twice, and a stranger's Take with false tags burns the invitation](../code/calc/security/attacks-flurry-budget.py). A key that holds `inv` or a bound nonce does not end for lack of budget, and any other key does so only once a value of its ledger lies below the reserve of a session with all makers. Erasing a state does not end its share, since pair keys and recorded offers reproduce it. So $`T`$ disks of a list, read at any times, give each of its keys until pair keys, KEM seed and `dk` are erased: [three disks read at different times give all four keys, in 3 of 3 plays, and two give none](../code/calc/security/attacks-flurry-pairs.py). A host also caps the open nonces and entered states that it keeps. Offers and Enters go only to known requesters. Caps hold per key and requester, rates per requester, and the coordinator knows them and stays within them.

At its owner, an opening, its pad and the vector under the pad are as secret as a share until the opening has been sent in the clear or has come back at a gated Answer. One read before Open lets the coordinator and $`T - 1`$ parties [cancel the honest piece under its vouch](../code/calc/security/attacks-flurry-keys.py): 48 bytes give a forgery under the honest vouch, in 3 of 3 plays. After one read before Reveal, [the party answers a challenge fixed before its Commit](../code/calc/security/attacks-flurry-signing.py), in 3 of 3 plays. The claim of section 9 needs the opening closed until all honest signers hold one and the same request. Timing may reveal the public matrix of ML-KEM and what [the crate for ML-DSA](../code/common/mldsa) lists of a signature's attempts, though both follow from seeds. Apart from this, the owner's work on these values up to then, and all work on seeds, streams, pieces, dealt values, nonces, shares, masks, covers, gates, pair keys, their secrets and the decapsulation key, must take time independent of them, and tags, and the own `op` at a gated Answer, must be compared in constant time. An output of `G` modulo $`q`$ may reveal which candidates it drops. Ledgers and challenges are public. All signers must map $`\tilde{c}`$ to the same $`c`$, bit for bit. Masks read $`\tilde{c}`$ alone, so they cancel between builds that differ there, and with $`T - 1`$ corrupt parties [the sum then reveals the first part of the key modulo small numbers](../code/calc/security/randomness-flurry-builds.py): modulo 8 to 45 from one to three sessions at 3 of 5, depending on the corrupt set, and whole, with a forgery, from four sessions at 7 of 10. Faults lie outside the proofs. A share is uniform modulo $`q`$, so a signer cannot test the norm of its response, and one fault in $`\lambda_{i,S}`$ or $`c`$ can show the key to $`T - 1`$ corrupt signers from a single response, [as in Whiteout's session](whiteout.md).<sup>sketch</sup>

A host that cannot exclude a return to an older state must keep Nilas's count, in the same kind of store and by the same atomic step, one per life. The count is created only at Offer or Enter, which refuse if it exists. It follows the state through Open, Finish and Take, and is compared and raised before Open, Finish or a Reveal of either form replies and before a gift tag is sent, each time as the last action, once the step has kept its request, since [one answer can be enough](../security/randomness-local.md#one-answer-can-be-enough) [to forge](../code/calc/security/randomness-flurry-one-answer.py) and a return also restores the ledger: [with the count left out at Reveal a return gives a forgery, and at Give eight returns pass on 1.6 <i>B</i>; with the count, in an ideal store, both are refused](../code/calc/security/randomness-flurry-copies.py). A count outlives its state and remains until the list's last date, after which it gives way only to Nilas's mark on `lid`, which Offer and Enter check. Enters are rate-limited too. A process that detects a return, or whose call of a step the store refuses, must wipe the reply that it held back and end, and a new process with a new epoch enters anew. A call of a step with no answer ends the state, and its reply is wiped too. [Tables C and D on copies](../proofs/resets-short-keys.md#9-the-hosts-count) list the inputs of host and store, and are binding where they require more. No theorem covers this duty. A breach of the store or its link counts as a read of the party on this list.

## 9. The gated form, for adaptive corruption

Three steps change. A key is gated if and only if the first free byte of its terms is 1, and each form of Commit refuses a key of the other form. A nonce passes only the Reveal and Answer of the form that made it. The coordinator proposes the terms, so a deployment that wants the adaptive claim must have its applications accept only gated terms at Open and Enter, or its verifiers or approvers test the byte. A host refuses, at Open and Enter, gated terms that have a second free byte below 32, and a verifier or approver that tests the first byte tests this too, since these values are kept for other forms, such as [the one whose slow path names a false tag](../proofs/adaptive-flurry.md#2-gated-flurry). The X.509 format of [the root](nilas-root.md) drops the byte, so there only approvers can test it. The value `life` of a state, the digest of the party's offer or the invitation of an entered key, is public. Signs are plus for $`j \gt i`$ and minus for $`j \lt i`$. Nonces are not rotated, so $`g = 0`$ in the sum and in Answer. Ledgers move as in Section 5.

```text
Commit(S || life[j] for j in S || n[j] for j in S):   after Open or Enter, which set next = 0
 1. abort unless S rises within D, |S| >= T, i is in S, life[i] is the own value,
    next <= n[i], n[i] - next < 2^20 and n[i] < 2^64 - 1 (8 bytes each);  next = n[i] + 1
 2. lab = G(label, kid || the request);  draw op, y1, y2, with lab between life and made;  made += 1
 3. x = A y1 + y2 + sum of +-G(cover, K[j] || lab || min(i,j) || max(i,j)) mod q
 4. (cm, pad) = G(nonce, kid || i || lab || op);  body = Enc(x) + pad mod 2^bw
 5. keep the nonce as in Section 5, with S and lab, which Reveal reads from it
Reveal: the nonce must have been made for this S, and rq = kid || mu || lab || S || F || salt || sum.
    The reply has |S| slots of 48 bytes: op in slot p and zero elsewhere, xored with
    G(gate, K[j] || cd || min(i,j) || max(i,j)) for each j in S, j != i, where cd = G(content, rq).
    The coordinator xors all replies and forwards the result as ops.
Answer: abort unless slot p holds the own op. OpenSum reads lab after the index.
```

If the xor does not match the digests, the coordinator takes a slow path of two more rounds, during which the bound nonce is kept, also at an abort. Both rounds abort unless $`i`$ made the nonce and its gated Reveal has bound it. Each signer sends `G(confirm, K[j] || cd || i || j)` for each other $`j \in S`$, and signer $`i`$ sends `op` in the clear, which its bound nonce keeps, once it holds `G(confirm, K[j] || cd || j || i)` from each other $`j`$. The coordinator tests these openings alone, under the `lab` of the Commit that produced the commitments, and it forms each Commit request once, since a second copy of its `lab` would meet later commitments. Under the conditions of Section 4, a false opening then names its sender<sup>[proof](../proofs/flurry-adaptive-steps.md#2-names-in-the-slow-path)</sup>. A false tag names a pair that contains a cheater<sup>[proof](../proofs/flurry-adaptive-steps.md#2-names-in-the-slow-path)</sup>, if, under the same conditions, all honest signers received one and the same Commit request, Reveal request, context and message. The pair is the tag's sender and receiver, and nobody else can check the tag. A bare refusal among more than two signers therefore names no pair. No step may reveal the tags that a signer expects, since [they release its `op`](../code/calc/security/attacks-flurry-signing.py). One cheater can thus [burn the reserves](../code/calc/security/attacks-flurry-signing.py) of every session that it joins without being named. A false slot of the xor identifies no cheater, since [any signer can change it](../code/calc/security/attacks-flurry-signing.py).

A party sends $`48 (\lvert S \rvert - 1)`$ more bytes per signature. The Commit request has $`73 \lvert S \rvert + 1`$ bytes, of which all but the numbers repeat while the set and its lives are unchanged. A change of signer set, or a restart of one signer, costs one round that needs no message. A nonce serves only the set and lives of its Commit, so nonces left behind still count toward the cap on open nonces. A Reveal that aborts before the reserve is paid takes such a nonce at no cost to the ledger. The coordinator may therefore send an empty Reveal, whatever its copies hold, and then uses that Commit no more. This request needs and spends no approval. Its refusal looks like a loss, so the coordinator repeats it if a Commit then fails. Finish carries `life` and `next` over, and Take keeps both. [The proof](../proofs/adaptive-flurry.md) covers adaptive corruption with no loss relative to [Theorem A](../proofs/flurry.md#3-theorems).

## 10. Test vectors

[A reference in Python](reference/flurry.py) recomputes each line of the [test vectors](reference/flurry_vectors.txt) that is not an input. Run `python3 flurry.py flurry_vectors.txt` in that folder.
