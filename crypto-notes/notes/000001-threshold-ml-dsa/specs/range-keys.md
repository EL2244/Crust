# Range keys: specification

This is the specification of the range-key protocol. A committee of $`N`$ parties generates a short-lived ML-DSA-65 key and all of its nonces in nine rounds of key generation, by means of holds, echoes, vouches and cards. It then signs in three rounds for each attempt, checked against a ledger, or in up to five while fewer than a third of the parties are faulty, assuming an honest coordinator and timely links. The Freshet specifications ([freshet.md](freshet.md), [freshet-bytes.md](freshet-bytes.md)) and the proofs for [Freshet](../proofs/freshet.md), [adaptive Flurry](../proofs/adaptive-flurry.md) and [range keys](../proofs/range-keys.md) build on it.

Companion files: the [idea page](../ideas/chain/range-keys.md), the [proof](../proofs/range-keys.md) and the [crate](../code/range-keys).

Conventions, the member list, terms, rows, the sampler and the functions `Enc`, `Dec`, `Challenge` and `Charge` are unchanged from [Nilas's specification](nilas.md). Dates are measured in block heights or seconds. Put in standard terms, dealers run verifiable secret sharing with public complaints, lots are tested by cut and choose, and an echo is a consistent broadcast authenticated with MACs. A *life* is the digest of a process's one-time key, a *seal* is a signature under that key, and a *card* is a certificate. The *host* of a party is the machine or program, with its store and all processes on that store, that runs it.

The crate omits the bars across lists (section 3), drops and the variant at 640 (section 4), and later leaders, replays, direct shares and, for direct parcels, anything beyond the coordinator's tests of fronts, parcels and complaints (section 6). [Tables A, C, D and E of the proof](../proofs/range-keys.md#8-parts-that-the-crate-does-not-build) spell out the inputs of these parts and of the judge of section 3, and wherever they demand more than this file, they override it.

## 1. Setting and parameters

Parties are numbered 1 to $`N`$, with $`4 \le N \le 128`$. At most $`f = \lfloor (N-1)/3 \rfloor`$ are corrupt. A *quorum* has $`Q = N - f`$ parties, and $`D = f + 1`$. All messages pass through a coordinator, which is not trusted for safety. A party stores its identity key, a secret `lasting` of 32 bytes, the deployment's `domain` of 32 bytes (drawn once, not by the adversary) and the member list. It must refuse a list with $`N \lt 4`$, a threshold other than $`D`$ or two equal keys. No signature verifies under a [blank](definitions.md#blank-keys) identity key or one-time key, and a blank encapsulation key counts as one that fails the checks of FIPS 203 in rounds 2 and 3. All else lives in the memory of one process, which serves one session on one list and domain. A party may stand on several lists. The proof on paper covers this if a corruption takes all that the party holds, and the bound that Lean carries to the code is for one list.

| Name | Default | Meaning |
|-|-|-|
| row | Nilas's row for $`T = D`$ | weights, $`b_w`$, radius of steering, budget $`B`$ |
| `L` | the smaller of 1,024 and $`\lfloor B/64 \rfloor`$ | nonces wanted, from 1 to $`\lfloor B/49 \rfloor`$ |
| `xy`, `xs` | 48, 15 | spare nonce lots and spare key lots of a dealer, each below 1,024 |
| `ny` | $`\lceil L D / N \rceil`$ | nonce lots that a dealer keeps |
| `nl` | `1 + xs + ny + xy` | lots of a dealer, numbered from 0; those below `1 + xs` are key lots |

The *shape* is `L` (4 bytes), `xy` (2) and `xs` (2). The *rule* is a byte of revision, 1, and then 30 numbers at 4 bytes each: six weights of the row, filled up with zeros, for each of the two parts of a share and of a nonce, then $`b_w`$, the radius, $`B`$, the number of offsets in `Challenge` (16), $`\tau`$ (49) and the worst charge (2,402). A party's number takes one byte, a lot's two and an index four. A *packed* vector over $`\mathbb{Z}_q`$ takes 23 bits per value, low bit first, in one run that is filled with zero bits to a whole byte. It is *malformed* if its length is wrong, a value is $`q`$ or more, or a fill bit is set. A lot's seed `sd` and opening `op` have 17 values each. In a hash, and where the coordinator sends an opening, they take 3 bytes per value (51 bytes).

`G(label, x)` is cSHAKE256 with the empty function name and the customization string `"range-keys/" || label`. A *digest* is its first 64 bytes. *Values* are read from the stream in blocks of 408 bytes, three bytes per candidate, with the top bit cleared and values of $`q`$ or more dropped.

| Label | Input | Output |
|-|-|-|
| `rho`; `list` | `domain`; the encoded list | `rho` (32); `lid` (64) |
| `once` | `seed` (64), `lasting`, `lid`, party | seed of an ML-DSA-87 key (32) |
| `kem` | `seed`, `lasting`, `sid`, party, dealer | seed `d \|\| z` of an ML-KEM-1024 key (64) |
| `ek` | an encapsulation key or a one-time key | digest |
| `session` | `rho`, `lid`, rule, shape, $`N`$ lives, terms (and the byte 1 in the variant of section 4) | `sid` (64) |
| `join` | `sid`, party, $`N`$ digests of keys | digest |
| `dealer` | `seed`, `lasting`, `sid`, dealer, the whole request of round 3 | 32 bytes `coin[l]` for each party, then values: `nl` seeds and 8 masks |
| `draw` | `sid`, dealer, lot, `sd` | bytes of the draws of `x1` and `x2`, then 17 values `op` |
| `commit` | `sid`, dealer, lot, `op` | `cm` (64), then a pad modulo $`q`$ (key lot) or $`2^{b_w}`$, read as in Nilas |
| `stream`; `tagkey` | `sid`, dealer, receiver, secret (32) | values; a key (32) |
| `digests`; `bodies`; `leaf` | all `cm` of a dealer; all its bodies; `G(ek)` of the key used, then the parcel | digest |
| `core`; `header` | `sid`, dealer, the header less `Sigma`; with it | digest |
| `weights`; `spares`, `spot` | the core; `deal`, dealer | values |
| `deal` | `sid`, `salt` (32), counted dealers, digests of their headers | digest |
| `plan`; `request` | `deal`, request of round 7; `plan`, `mu`, index, sum | digest |
| `tag` | key, sender, receiver, digest | 32 bytes |
| `group`; `mark` | the $`D`$ values `cm` of a nonce, by place; the sum of its bodies | digest; 32 bytes |
| `coordinator` | a secret `seed` (64) of the coordinator, new for each use and never revealed | values for decoding, or for the order `P`; no party recomputes them |

## 2. Lots, shares and echoes

A *lot* is one short vector with a commitment to its image.

```
Lot(i, a, sd):
 1. (x1, x2, op) = G(draw, sid || i || a || sd)    weights of a share for a key lot, else of a nonce
 2. (cm, pad) = G(commit, sid || i || a || op)
 3. body = A x1 + x2 + pad mod q  (key lot),  or  Enc(A x1 + x2) + pad mod 2^bw  (nonce lot)
 4. dealt values: sd, op, x1 mod q                 1,314 values; x2 is not dealt
```

To *test an opening* of lot `a` of dealer `i`, refuse a value of $`q`$ or more, run step 2, and compare `cm` with the entry in the party's own copy of the dealer's list.

**Shares.** A dealer's *row* holds the dealt values of its lots in order, then its 8 masks. Each entry lies at 0 on a polynomial of degree $`f`$, and party `l` holds the values at `l`, its *points*, written in brackets. The dealer's *base* is 0 and the $`f`$ parties that follow it in cyclic order. These read their points from `G(stream)`, which with the row fixes all polynomials. Each other party gets an *item*, its points less its stream, packed. The *parcel* of a party is its ciphertext, followed by its item if it has one.

**Sums.** For a list of lots, each repeat `r` reads 1,314 values `beta[k]` and then one value `alpha[a]` for each lot in order. `Sum(r, from)` adds `alpha[a] * beta[k] * [value k of lot a]` over the lots and over `k >= from`. The *score* `r` of a row or of points, for `r < 8`, is mask `r` plus `Sum(r, 0)` over all lots, with values from `G(weights, core)`. A false dealing passes the scores with chance $`(2/q)^8 \lt 2^{-175}`$ for each hash, which is about 88 bits against a quantum search. Scores serve progress and blame alone, and are sound only under a leader that forwards all complaints.

**Decode.** The coordinator folds each sender's vector by two secret, fresh, uniform combinations, finds for each by Reed-Solomon decoding a polynomial of degree $`f`$, keeps all senders that lie on both, which must be $`2f + 1`$ or more, and interpolates their vectors at 0. It may identify the other senders as cheaters. For `z`, which the verifier tests, it may first try any $`D`$ senders. For openings, which a digest tests, it tries $`D`$ senders where decoding fails. In round 6 it always decodes. A false vector passes both combinations with chance $`q^{-2}`$, and the decoded value may then be false. So the coordinator fails or identifies a dealer only on a decoded value, and only after a test place by place: each vector that it kept must lie on the polynomials through the first $`D`$ of them. If this test fails, it decodes again with fresh combinations. Beside at most $`f`$ false vectors it thus names no sender of a true vector, and a dealer only on the values that were shared, whatever the combinations. That honest senders hold true vectors rests on the scores. Where complaints are missing, a false dealer needs them to pass only at $`f + 2`$ honest parties of its choice, and an honest sender can then be named with chance up to $`\binom{N - f}{f + 2}(2/q)^8`$ for each hash ($`2^{-161}`$ at 25 parties, $`2^{-93}`$ at 128).

**Echo and hold.** To *echo* a digest `d`, party `i` sends `G(tag, k[i,l] || i || l || d)` for `l = 1..N`, with zeros at its own place, where `k[i,l]` is the tag key of its dealing to `l`. The coordinator sends each party the $`N`$ tags made for it. Party `l` *holds* `d` once it has echoed `d` and has valid tags from $`Q - 1`$ other parties, each a dealer that it found good. Its own place never counts. It computes `d` from what it has stored. A process echoes one deal, one plan, and one digest for each index.

## 3. Key generation (nine rounds, ahead of need)

A process takes the nine rounds in order, each once, and refuses a request for any round but the next. A failed test ends its part in the session, too few tags included. The verdicts of round 4 are no failure. A coordinator with too few replies may keep its state and ask for more. It needs $`Q`$ dealings that pass to open round 4 and $`Q`$ well-formed verdicts to open round 5. It must still wait in each round for all honest replies, which it cannot count: a missing complaint leaves a false dealer counted, and the session can then fail with nobody identified. A missing honest dealing lets the key pass, but the tags of that party never count under it, so $`f`$ silent parties can then stop the key. A key with under $`N`$ flagged dealers in round 4 is therefore replaced once the missing party answers again, and each such session counts in the bound. One faulty party can force this again and again with nobody identified, so the rate of Hello (section 7) is the only cap. A host serves a repeated request from a cache, keyed by requester, process, round and bytes, and never runs the step again, since a late repeat would end the party's part. The requester names each Hello, and a name that is new for this requester, party, list and domain starts a new process. More replies cannot help if under $`D`$ dealers are left in round 5 or 6, or if a kept key lot has a false opening.

| Round | Request | Reply |
|-|-|-|
| 1 Hello | empty | life (64) |
| 2 Join | $`N`$ lives | $`N - 1`$ keys (1,568 each), signature |
| 3 Deal | $`N`$ flags; for each other flagged party its $`N`$ digests, its key for this dealer and its signature | header, seal, `nl` digests, bodies, parcels of the flagged parties |
| 4 Check | $`N`$ flags; for each flagged dealer, never the party itself, its header, seal, digests and this party's parcel | $`N`$ verdicts, then the seed (64) of each complaint |
| 5 Echo | `salt`, counted dealers | $`N`$ tags |
| 6 Spares | $`N`$ tags | one packed vector |
| 7 Echo | sum (4,416), `K` ($`D`$), `p` (1), `P` (`p`), a mark for each of the `L'` nonces of round 8 | $`N`$ tags |
| 8 Open | $`N`$ tags | $`17 D`$ values, packed |
| 9 Vouch | $`D`$ openings | signature |

A flag is 0 or 1. Lists of parts go by rising number.

**1, Hello.** The host first tests that the party's identity key is listed at place `l`. Party `l` draws a one-time ML-DSA-87 key from `G(once)`. Its *life* is the digest of the public key. The coordinator lists zeros for a party that sent none.

**2, Join.** The application gives shape and terms. The party tests that the identity key is listed at its place, that the shape is in range, that the terms fit the list and that its life is listed at its place. It computes `sid`, draws a key pair `(ek[l,i], dk[l,i])` for each dealer `i`, and signs `G(join)` over the digests of these keys (zeros at its own place) under the context `"range-keys/join"`. The coordinator flags the parties whose signature passes and whose keys pass the checks of FIPS 203. It sends round 3 to the flagged parties alone, with the same flags.

**3, Deal.** Dealer `i`:

```
 1. test: Q - 1 or more others are flagged; each key matches the digest at place i and passes FIPS 203;
    each signature passes on G(join) under "range-keys/join"
 2. flagged l: (ct[l], secret[l]) = Encaps(ek[l,i]; m = coin[l]);   other l: secret[l] = coin[l]
 3. form the lots and the row; share it;  k[i,l] = G(tagkey, sid || i || l || secret[l])
 4. header = G(digests) || G(bodies) || leaf[1..N] || Sigma     leaf = zeros for i and for parties with no flag
    Sigma = the 8 scores at each point of the base in turn, packed as one vector
 5. seal = one-time public key || its signature on G(header) under "range-keys/deal"
```

The test at place `i` carries the whole key. A seed that a complaint reveals opens every ciphertext under its key, so each key must serve its one dealer. The dealer keeps `sid`, shape and terms, its own points, digests and `G(header)`, the keys `k[i,l]`, the seeds and digests of its own KEM keys and the lives of the flagged parties. It erases all else, the one-time signing key too.

**4, Check.** The coordinator drops each dealing from a party with no flag in round 3, and each whose length, one-time key (against the life), signature, `G(digests)`, `G(bodies)` or leaves fail. Party `l` finds dealer `i` *missing* (1) if it has no flag here or had none in round 3, if the one-time key does not give the life of `i`, or if the signature, `G(digests)` or the leaf fails. Else it decapsulates and forms its points. If item and `Sigma` are well formed and each score equals the value at `l` of the polynomial through `Sigma`, it finds `i` *good* (0) and keeps points, digests, `G(header)` and `k[i,l]`. If not, it *complains* (2) and reveals the seed of `dk[l,i]`. Its verdict on itself is good, and it erases its other seeds. A complaint convicts if the seed gives the key that the leaf names and the same test fails, which anyone can repeat who is shown the inputs of `sid`, the dealer's join, header, seal and parcel. **Such a judge forms `lid` from the list whose key it reads, takes `N` from this list, refuses a join or header of another length, forms `sid` itself, and convicts only if the dealer's signature passes on `G(join)` for this `sid` under the key listed at its place, the one-time key gives the life at this place, the seal passes on `G(header)`, and the parcel has its length and gives the leaf of the complainer, another party than the dealer.** The crate's judge takes $`\rho`$ from its own domain, and [section 8 of the proof](../proofs/range-keys.md#8-parts-that-the-crate-does-not-build) bounds its false convictions. The judge refuses a session whose rule is not that of its own build. A complaint that does not convict identifies its sender as a cheater only to the coordinator that forwarded this header to this sender, since a dealer may seal two. So a coordinator forwards at most one dealing of each dealer, the same to all parties, judges complaints on it alone, and takes no further dealing once round 4 has opened.

**5, echo of the deal.** The coordinator counts the dealers that it neither dropped, convicted nor caught in an earlier session on this list, and draws a fresh salt, in secret and after the dealings are in, since a dealer that knows it can grind a false key lot past the spares. Only a conviction carries over to another list, by identity key, since decoding can name an honest dealer or sender on a list with $`f + 1`$ liars. A read of a process between rounds 1 and 3, or of its seed of Hello beside `lasting`, reveals the one-time key. With the join of this process, a false header under that key then convicts the party at a judge, and bars it on all lists for as long as they hold its identity key. A party tests that $`D`$ or more dealers are counted, in rising order, and that it found each good. It echoes `deal`, formed from the digests of the headers that it took itself. So all holders have the same lists of `cm`.

**6, spares.** A party that holds `deal` sorts the lots of each counted dealer `i`:

```
 1. u[0..m] = values of G(spares, deal || i);  the kept key lot is u[0] mod (1 + xs), and the other key lots are spare
 2. put the m = ny + xy nonce lots in a row;  for j = 0..m-1: swap places j and j + (u[j+1] mod (m - j))
 3. the first xy lots of the row are spare, and the others are kept, in this order
```

For each counted dealer it sends `[sd]` of the spare key lots in rising order and of the spare nonce lots in the order of the row, then `Sum(0, 17)` and `Sum(1, 17)` over these lots alone, with no mask and with values from `G(spot, deal || i)`. The coordinator decodes and runs `Lot` on each spare. A dealer *passes* if all digests, bodies and sums agree.

**7, echo of the plan.** Only a party that holds `deal` takes this round. The coordinator puts the passing dealers in a random order `P`, takes the first $`D`$ of them, rising, as `K`, and adds the bodies of their kept key lots modulo $`q`$. Bodies are packed as in Nilas, and a value of $`q`$ or more in a key body is reduced. For each nonce of round 8 it adds the bodies modulo $`2^{b_w}`$ and sends `G(mark)` on the sum. A party tests that the key's sum has no value of $`q`$ or more, that there is one mark for each nonce, that `K` rises and lies in `P`, and that `P` holds distinct counted dealers. It echoes `plan`. Nobody tests whether the sums are right.

**8, opening of the key.** A party that holds `plan` sends `[op]` of the kept key lots of `K`, and sets `[s1]` to the sum of their `[x1]`. With `p` dealers in `P` there are `L' = min(L, floor(p ny / D))` nonces. Nonce `v` takes the places `vD` to `vD + D - 1`. Place `x` names entry `x mod p` of `P` and entry `floor(x / p)` of that dealer's kept nonce lots, counted from 0. So a nonce sums lots of $`D`$ distinct dealers, and no lot serves twice. For each `v` the party keeps `[y]`, the sum of the lots' `[x1]`, their `[op]`, `G(group)` and the mark, beside `plan` and the digests of `K`. It erases all other points.

**9, vouch.** Only a party that holds `plan` and ran round 8 vouches. Without the hold, a coordinator could open the key with the others, and then give this party a sum that leads to a key of its own. The party tests again that the identity key is listed at its place, tests each opening, sets `t = sum - (sum of pads) mod q` and `pk = pkEncode(rho, t1)`, and signs `lid || pk || terms` under `"range-keys/vouch"`. The coordinator sends this round only on openings that give their digests, and takes only vouches that pass. A *card* is `pk`, the terms, $`D`$ rising numbers of parties and their signatures.

## 4. Signing (three rounds)

Signing follows round 9. A failed test gives no reply and changes nothing, except that a hold, a charge or, in the variant below, the mark *refused* stays.

| Round | Request | Reply |
|-|-|-|
| 1 Echo | index, sum ($`192 b_w`$) | $`N`$ tags |
| 2 Open | index, $`N`$ tags | $`17 D`$ values by place, packed |
| 3 Answer | index, a flag that asks for a share, $`D`$ openings by place, and $`N`$ tags for a party with no hold | 1,280 values, packed, or nothing |

**1, echo.** The application gives `(v, ctx, M)`, which is its approval. An approval is given to one process, so it names the key. A host files processes and approvals by `lid`, the party's number and `plan`, and never by `pk`, which a run on an unfit list can copy. A party tests that the request names this `v`, that `v < L'` and that the sum gives the mark of `v`. It computes `mu` itself from `pk`, `ctx` and `M`, as FIPS 204 does, and then `G(request)`. If it has echoed for `v` before, it sends the same tags again for the same digest and refuses any other, with no change of state, so a leader that drops echoes burns nothing. Else it keeps `mu`, the sum and `G(request)` for rounds 2 and 3, and echoes `G(request)`.

**2, open.** A party that holds the request sends `[op]` of the $`D`$ lots.

**3, answer.** The coordinator sends the openings to all parties that echoed. A party that holds the request runs steps 1 to 3 only if `v` is not yet charged, and step 4 whenever a share is wanted:

```
 1. test the openings against G(group)
 2. w = Dec(sum - (sum of pads) mod 2^bw);  (kappa, w1, ctilde, c) = Challenge(w, mu);  e = Charge(c)
 3. test S[j] + e[j] <= B 2^32 for all j;  S = S + e;  [y] = [y] + c [s1] mod q;  index v is charged
 4. test that v is charged;  n = number of indexes below v that are not charged;  test S[j] + 2402 n 2^32 <= B 2^32 for all j;  send [y]
```

The coordinator decodes `z`, adds 1 to coefficient `kappa` of its first polynomial, forms the hint and tests the signature. In calm it asks only $`D`$ parties for shares in rounds 2 and 3, in turn. If the result fails its test, it asks the others and decodes. If the decoded result fails too, it starts again at a new index. Several indexes may be open at once, and a party that missed an index catches up by the same messages. A party may erase `[y]` of a charged index once the attempt is over, that is, once it has seen the signature or a time that parties and coordinators share has passed. It then sends nothing in step 4, so progress and blame for an index hold only until then. It keeps `[op]`, so that a later leader can replay the index. It must not erase `[y]` of an index that is not charged, since step 3 on an erased value would [reveal `c [s1]`](../code/experiments/attacks-range-keys/variants/range-erased-share.toml), unless it *drops* that index for good. A dropped index gets no reply and still counts in `n`.

An index that is never charged holds 2,402 units of the budget for good. That is the price of a skipped index, of a request that parties saw in different forms, and of a false opening. The whole budget covers 94, 48, 23 and 11 such indexes for $`D`$ up to 9, 17, 33 and 43.<sup>[computed](../code/calc/short-keys/range_keys.py)</sup> A variant answers no challenge whose charge passes 640 at some root ([one in 10,000](../code/calc/short-keys/lives.py)), as Flurry does. It charges such a challenge nothing, counts it as zero in [Lemma R6](../proofs/range-keys.md#3-lemmas), marks the index *refused*, leaves it out of `n`, gives it no reply and erases its `[y]`, and holds 640 for an open or dropped index. Its rule holds 640 as the worst charge. All parties of a key must run one form, so a deployment fixes the form once, and the variant appends the byte 1 to the input of `session`.

## 5. Verification

**With the list.** Take the list from a trusted source, and refuse it as section 1 says. Test that the card has $`D`$ signatures of distinct listed parties on `lid || pk || terms` under `"range-keys/vouch"`, that the terms fit the list, that `pk` begins with the deployment's `rho`, that the height which the message names (on a list whose dates are seconds, the time of the verifier's own clock) lies within the terms, and ML-DSA.Verify on the message. If a list and a domain serve two chains, terms, context or message must name the chain.

**Under a root.** Each approver of the root makes these tests on list, card and terms, applies the root's policy, and approves `lid || pk || terms` under the context `"nilas-root/range-keys"`, which is the string of the plain format in [code/nilas-root](../code/nilas-root). For a list whose dates are seconds, an entry may take [the X.509 format](nilas-root.md#3-the-x509-format) in its place. A client then checks two stock signatures and the terms. If the root serves more than one list, the client must also compare `lid`, or a key of another list passes. If it serves one list on two domains, the client must compare `rho` too, or terms, context or message must name the chain.

## 6. What a chain must give

The protocol needs three things from a chain, and trusts none of them for safety.
- *A coordinator.* Any party can play it, since all that it handles, but for its own seeds, is public or encrypted. Progress needs an honest one for each key generation, so leaders take the role in turn. The leader of a key generation publishes the `L'` sums, since parties never see bodies. Nobody tests these sums, so a key from a faulty leader can carry a card, sign at first and stop within its range, with nobody identified. A conviction convinces everyone, and other findings against a party convince only whoever decoded or, for a complaint that does not convict, the coordinator that forwarded the header. A later leader names a dealer only against digests that give its own `G(group)` under a plan that it holds. Parties may send shares to each other directly, and then a round is one message delay. Parcels may travel directly too. They hold only ciphertexts and padded points, so a dealer's host keeps them through round 4. Before it opens that round, the coordinator sends the headers, asks the host of each party with a flag in round 3 which parcels are absent, have a wrong length or miss their leaves, fetches these from their dealers, tests their lengths and leaves and relays them, and drops a dealer whose parcel does not come or fails. A party with no flag has no parcel, so its report would drop all dealers. It forwards only headers, seals and digests otherwise, and judges a complaint only on a parcel that gives its leaf, which the complainer's host sends with it. Without such a parcel the complaint changes nothing, and nobody is identified. A host tests the length of each parcel before it joins them, and clears the flag of a dealer for which no parcel of the right length is left, since a long parcel [would move those of honest dealers](../code/experiments/attacks-general/variants/joins-left.out). It replaces no parcel that passed when it was asked, joins a relayed parcel before a kept one, and keys its cache by the request as it came. [Theorem P](../proofs/range-keys.md#2-theorems) covers relayed parcels alone.
- *A rule for requests.* The application approves the digest of a finalized block whose height (on a list whose dates are seconds, the time of the application's own clock) lies within the terms, for one index. The index of a block, and of a retry, must follow from the chain by one rule for all, which gives each index one pair of context and message, since `mu` reads both. Otherwise a faulty leader shows one index with different messages to different parties, no quorum holds it, and it burns 2,402 units of the budget. The marks of round 7 bar the same attack with sums. A rule that keeps indexes for retries at each height skips those that no retry uses. With two indexes for each height and nobody corrupt, a key then signs only about as many blocks as its budget covers skipped indexes (section 4), unless the applications approve the unused indexes too and leaders run their three rounds with no share, which halves the blocks of a key. A faulty leader can also sign its block with $`f`$ corrupt shares and one honest share, and send round 3 to nobody else. The other ledgers then hold 2,402 units for that index, with nobody identified, until an honest leader replays its three rounds with no share, for which the applications give the same message again.
- *A schedule of keys.* The next key is made while the present one serves, for the next range of heights or the next committee, and again whenever restarts leave fewer than $`Q`$ processes with shares or a key stops signing.

Two finalized blocks at one height can both be signed only at two indexes, so a fault of consensus does not reveal the key.

## 7. Duties of an implementation

Shares, seeds and tag keys stay in the memory of the process that made or received them, and are erased when the terms end. The caller erases each fresh seed after its step, since with `lasting` it rebuilds keys and lots. A party whose process is read between rounds 2 and 8, or whose seed of Join is read beside `lasting`, can be [led to vouch for a false key](../code/experiments/attacks-range-keys/tests/range_keys.rs), and it counts among the $`f`$ in all sessions on the list, since a vouch names no session and $`f + 1`$ such vouches on equal terms fill a card. A read at any time that reveals the identity key, or lets the reader sign with it, counts on each list that holds this key. So this key best signs outside the memory of the process, on the strings of rounds 2 and 9 that the party's own steps give. The crate has a form of these two calls for such a signer, and its other form signs in the memory of the caller. Rounds 1, 2 and 3 each draw a `seed` of their own, uniform and secret, and `lasting` is drawn once, uniform and apart from the identity key. Fresh seeds never repeat. Their source keeps its state outside the memory of processes, and no state of it gives an earlier seed again. No image of memory runs twice: at $`N = 3f + 1`$, one copied process beside $`f`$ corrupt parties can give one index two holds, and so the key ([copies and restarts](../proofs/resets-range-keys.md#5-the-budget-is-exact)). A dealer that deals twice on one seed deals a new row unless the whole request repeats, since `G(dealer)` reads the request, and it counts in the budget for copies only at a decision where it echoes two values. A process serves each request as one atomic step. All parties must compute spares, layout and `c` alike, bit for bit, since a spare in use or two challenges on one nonce reveal the key too. `sid` names the rule, so builds that differ in it share no session. No step tests the rest. If honest parties run two builds with one rule that differ in `c`, key generation passes, and one index shows the share of `s1` of each party on the build that fewer parties run: one such share beside $`f`$ corrupt ones gives `s1`, and with $`D`$ parties on each build the coordinator alone can [read it](../code/experiments/attacks-range-keys/variants/range-other-build.toml), with nobody corrupt. So a build that changes a step, or a constant outside the rule, must take a new revision. A fault in `c` at one party acts as another build, and no proof covers faults. A key needs $`Q`$ live parties on one rule, so the processes of the old build serve on until $`Q`$ new ones beside them have made a key. A card names no rule, so a list is as safe as the weakest rule under which its honest parties vouch, and a rule that is withdrawn as unsafe needs new labels and contexts. A deployment fixes `xs` once, and its applications approve no shape with another value, since the bounds in Lean with digests for names take one number of key lots for all sessions. A party answers Hello only to known requesters, at a limited rate for each, and a host passes rounds 2 to 9 only from the requester of the Hello. A faulty requester can leave its sessions unfinished at this rate, and each process then keeps its secrets until its terms end, or for good if it never joined. So a host ends and erases a process that has not vouched within a time from its Hello that parties and coordinators share, which acts as a restart. This time must cover nine rounds at their longest waits, and with direct parcels two more for each of up to $`f + 1`$ asks (by the sketch after Table E of the proof), or silent or late parties can stop each key generation. This rule does not end a session that a faulty requester finishes, and each of its processes keeps its shares until its terms end. Progress and blame need authentic links between each party and the coordinator, and between parties wherever they send shares to each other directly, with each reply bound to its process, round and index, and each report on parcels to its ask, since a forged Hello puts an honest party out and a forged complaint names it. A verifier on a list of heights reads no clock, so $`f + 1`$ identity keys that leak later can certify keys for old heights. On a list in seconds they can do so up to the list's last date, and a true signature passes only until its terms end. Identity keys sign nothing else under the two contexts of this protocol, and serve no interface that takes `mu` or a formatted message from outside. All work of a party on seeds, streams, lots, shares, unopened pads, KEM secrets and tag keys takes constant time. A stream or pad may reveal which candidates it drops, and the test of scores and each comparison of tags reveal their outcome alone. The stock signer, on the one-time key too, lies outside this duty, and [its crate](../code/common/mldsa/README.md) says what its time reveals. Keys from derived seeds, encapsulation with a given coin and shown seeds use the internal functions of FIPS 203 and FIPS 204. A precomputation on the matrix serves against all keys of one deployment. [Test vectors](../code/range-keys/vectors) pin each use of `G` by a party, single lots, the sorting of lots and whole runs. Whole runs also read the crate's test seeds and its own draw of `P`, which this file does not print.
