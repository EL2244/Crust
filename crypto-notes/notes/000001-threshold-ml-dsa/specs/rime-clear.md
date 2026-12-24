# Clear Rime: specification

Clear Rime reuses the stock pieces and the short shares of [Rime](rime.md) but sends its responses in the clear, for the coordinator to test one by one. Its audits, excuses and judge are those of [the open form](rime-variants.md#6-the-open-form). The idea behind it is explained in [the page on identifiable abort](../ideas/test-split/rime-cheaters.md#clear-rime-masking-the-fractional-part). This form has no claimed bound on forgery or on naming. It has code in the [Python reference](../code/rime/reference/clear_form.py) and in the [Rust crate](../code/rime/src/clear.rs), and the crate matches its [vectors](../code/rime/vectors/clear.jsonl).

## 1. Overview

When two signers each take half of a piece, the hidden piece mod 2 would be readable from the fractional part of one response. In Rime a mask mod $`q`$ covers all of the response. Clear Rime restricts the mask to the fractional part and builds it into the nonce. Each signer draws twice its nonce with a prescribed *residue* mod 2, and across the signers these residues sum to zero. The residue goes into the commitment, so an audit can open it.

Suite 14 (form clear-65) and suite 16 (form clear-87) inherit key generation, the key check, Cell, Open, Steer and Combine from suites 1 and 3, with (V9) applied to the shares of section 2. Check and (V1) accept no option bit for these suites, which is why their key generation has no locks ([section 1 of the variants](rime-variants.md#1-which-variants-are-there)). Sessions come in two *modes*, told apart by one byte. In mode 0, two rounds follow the message. Mode 1 runs fewer attempts and sends the outcomes first, with the responses following on request. Live attempts in a session number $`K`$, which is $`K_0`$ or $`K_1`$ depending on the mode, and Commit holds $`K' = K + 4`$ attempts.

## 2. Shares and parameters

In a signer set $`S`$ the *carriers* of a piece are its two least holders in $`S`$, or its sole holder. Carriers split the piece evenly, and other holders take none of it. This agrees with the even split of the main specification except at 3 of 5, and it gives $`L = 2`$ for $`N \gt T`$. At $`N = T`$, $`L = 1`$, there are no residues, and all steps on them are left out. The integer share $`\hat{\mathbf{s}}^{(i)}`$ and $`Z = 64L^2V`$ follow as in the main specification. Qb and Phi are as in the open form, and one pair serves all signers. The rows come from [fractions_rows.py](../code/calc/rime/fractions_rows.py).

```text
suite 14:  T N K0 K1 V hid lnMZ nom tilt off nb Qb Phi
2 2 12 5 222800000 21372 6652000000 18950000 32 -32711544669 5 29240000 39194
2 3 15 6 225500000 21498 30570000000 98850000 32 -31857919919 6 150500000 36175
2 4 17 7 228200000 21623 34090000000 118700000 32 -32546188428 7 182700000 33838
2 5 19 8 230900000 21748 37150000000 138400000 32 -32667521254 7 213400000 31977
3 3 31 12 161200000 22369 5749000000 18950000 32 -32810328916 5 29350000 34120
3 4 49 19 166900000 22748 29580000000 118700000 32 -32387274638 7 182600000 28558
3 5 84 31 170700000 22997 37280000000 178000000 30 -30487825351 7 274400000 23014
4 4 83 31 128000000 23116 5206000000 19770000 34 -33694018438 5 30180000 29973
4 5 220 80 133900000 23621 29440000000 144200000 32 -31197568697 7 218200000 21937
5 5 244 89 107200000 23747 4839000000 19770000 34 -33711198307 5 30250000 26526

suite 16:  T N K0 K1 V hid lnMZ nom tilt off nb Qb Phi
2 2 9 4 194400000 19999 4255000000 8484000 32 -35083440358 4 14500000 45492
2 3 10 5 199400000 20248 19570000000 42420000 32 -35750234031 5 73150000 43299
2 4 11 5 201900000 20371 21750000000 50900000 32 -36238786560 6 88370000 41378
2 5 12 5 204500000 20498 23760000000 59390000 32 -36509369500 6 103500000 39735
3 3 18 7 139600000 20870 3651000000 8484000 32 -35197256991 4 14550000 41287
3 4 26 10 144900000 21247 18670000000 50900000 32 -36213016757 6 88490000 36549
3 5 38 14 148400000 21493 23440000000 76350000 32 -36710159221 6 133700000 31501
4 4 38 15 111300000 21623 3301000000 8484000 32 -35304631174 4 14590000 37864
4 5 78 29 116700000 22117 18500000000 59390000 32 -36626407359 6 104000000 30663
5 5 86 32 93400000 22247 3061000000 8484000 32 -35337917170 4 14620000 34876
```

Let $`n_1`$ and $`n_2`$ be the numbers of coefficients in the two parts, and $`n = n_1 + n_2`$. A response has $`b = 19 + L`$ bits a coefficient.

## 3. Nonces with a residue

Twice a nonce is twice a Gaussian sample plus four bits for each coefficient, less 2. Three of the bits are uniform, and the fourth sets the residue. Strings are read as bits, the lowest first. F takes two further purposes, RESIDUE = 11 and DIGITS = 12.

```text
PairSeed(l, j, rl) = F(kappa_il, RESIDUE, j, rl)[0..48]
Residue(i, j, rl, ps_l for the other l in S) = xor over l of H("residue", [rl, le(pair(i, l), 4), j, ps_l], n / 8)

Nonce(i, j, np, tk, res):   key || label = np xor H("nonce", [tk, j], 96)
    x = Sample(key, NONCE, label, 32 V - 1/4, V - 1/4)
    d = a0 + a1 + a2 - 2,  for the first three runs a0, a1, a2 of n bits in F(key, DIGITS, 0, label) || F(key, DIGITS, 1, label) || ...
    return Y = 2 x + d + ((res - d) mod 2)                  at L = 1:  Y = Sample(key, NONCE, label, 32 V, V)
```

The nonce is $`\bar{\mathbf{y}} = \mathbf{Y}/L`$, and its image is $`L^{-1}(\mathbf{A}\mathbf{Y}_1 + \mathbf{Y}_2) \bmod q`$. Signer $`l`$ has the public vector $`\hat{\mathbf{t}}^{(l)}`$, which is $`L`$ times the image of its share: the sum of $`\mathbf{t}_U`$ over the pieces that it carries with another signer, and of $`L\mathbf{t}_U`$ over those that it carries alone. A response is $`\hat{\mathbf{z}} = L\mathbf{z}`$, a vector of integers.

```text
Centre(hi) = (2 hi + 1) q >> 11
gap = A zhat - c that^(l) - L Centre(hi), centred mod q
Short(zhat):  every |zhat| <= L isqrt(1058 V),   every |gap| <= L (isqrt(529 V // 16) + 4100),
              5 |zhat|^2 <= 6 n1 L^2 32 V,   and   5 |gap|^2 <= 6 n2 L^2 (V + 5592406)
```

Rule is that of the open form with $`\hat{\mathbf{s}}^{(i)}`$, with $`\mathbf{Y}`$ for $`\bar{\mathbf{y}}`$ in line 1, and with r = 2 isqrt(2^63 max(Qb − Q, 0) Z), whose argument stays under $`2^{127}`$. The products of lines 4 and 6 can reach $`2^{128}`$ and must not wrap.

## 4. A session

Offer and Coin are those of the open form, with one change: the request of Offer also holds the mode of the handle, a party refuses a mode above 1, and hd = H("handle", [le(mode, 1), list]). As in bound sessions, hds joins the handles of all signers in $`S`$. Live is that of the open form, and *audited* packs the four removed indices in increasing order, two bytes each. Seeds, coins and blurs take the index $`j \lt K'`$. Outcomes, want and the parts of sum follow the live attempts in order.

```text
Commit(hd, salt, S, hds, next mode + 2 * mode), refused unless mode is that of hd:
 1  (V12) on S, and hd stands at the place of i in hds
 2  tk = H("token", [gid, i, hd, salt, S, hds]);   rl = H("residue-label", [gid, S, hds])
 3  for j < K':  ps_lj = PairSeed(l, j, rl) for the other l in S;   Y_j = Nonce(i, j, np_j, tk, Residue(i, j, rl, ps_lj))
                 hi_j = Cell(image of Y_j / L);   abort if a draw fails
 4  draw the blurs g_j as in the open form, with n1 for 1280
 5  sd = F(kappa_i, TAG, 2, tk)[0..48];   cm || pad = H("commit", [gid, i, S, sd], 64 + 10 n2 K' / 8)
 6  send cm, pack(hi + pad, 10), list and a new handle in the next mode

Reveal(hd, aud, cm_l for l in S, sum, ctx, msg):        sum holds the K live parts
 7  (V12) to (V14);   ssid = H("session", [gid, mu, S, hds, le(mode, 1), audited, aud, the joined cm_l, sum])
 8  send sd;  for each j in audited, ns_j and ps_lj for the other l;  tag_il = F(kappa_il, TAG, i, ssid)[0..32] for the other l
 9  keep a record (gid, i, S, rl, ssid, audited) under hd, apart from the state, and erase it when the session's timer ends

Sign(hd, sd_l for l in S, tag_li for the other l):
10  (V15), with S among the parts of the hash.   (V18) on the tags; if it first fails at l, send 1 || le(l, 2) and stop.
11  pick_j = Steer(mu, Open of the live part j);   abort if no attempt has a pick
12  for each live j: outcome_j as in the open form, with Rule on Y_j;   zhat_j = Y_j,1 + c_j shat_1
                     if outcome_j = 1 and Short(zhat_j) fails: outcome_j = 3
13  send 0 || pack(outcomes, 2), then cs_j for all outcomes 2, then in mode 0 pack(2^(b-1) - zhat_j, b) for all outcomes 1
    in mode 1 keep the responses of outcome 1 under hd

Respond(hd, want), in mode 1, at most twice:
14  (V24) want has K bits; in the first call at most four are set; each set bit has outcome 1 and was not wanted before
15  send pack(2^(b-1) - zhat_j, b) for the wanted j;   after the first call keep the other responses
```

For each attempt at most one of three things ever leaves: $`\mathit{ns}_j`$ with the $`\mathit{ps}_{lj}`$, or $`\mathit{cs}_j`$, or $`\hat{\mathbf{z}}_j`$. The tags let a signer respond only if all honest co-signers bound the same session, and so saw the same audits. The coordinator draws aud after all commitments and the message. It combines $`\mathbf{u}_j + L^{-1}\sum_l \hat{\mathbf{z}}_{l,j} \bmod q`$ for the attempts to which all signers respond. In mode 1 it asks first for up to four such attempts, and then, if none gave a signature, for all others. It may hold handles of both modes. In [the schedule for two signers](rime-variants.md#7-two-signers-save-a-round) the local signer's tag travels with its sd, (V18) still applies, and the coordinator compares the pair seeds once it has the remote reply.

## 5. The judge, and disputes

The coordinator tests each message of signer $`l`$. A message that fails a test, or has a wrong length or encoding, *convicts* $`l`$. An empty value is silence, and replies travel in [frames](rime-variants.md#6-the-open-form) as in the open form.

| Step | Test |
|-|-|
| Commit | Lengths are exact, and the hash of mode and list is hd. |
| Reveal | sd gives cm. Each audited seed gives its digest. With the pair seeds that $`l`$ sent, its nonce does not fail and gives that part of hi. |
| Sign, Respond | A complaint names another party of $`S`$. Outcomes are 0 exactly where there is no pick. Each opened cs gives its digest and a coin of $`2^{48}`$ Phi or more. Each response is Short. |
| Attest, Accuse | The signature verifies. The key has the identifier that public lists. |

A *dispute* concerns a pair $`(i, l)`$ and one *cell* of $`F`$ under $`\kappa_{il}`$. It arises in two ways. The two parties sent different seeds for an audited attempt, and the coordinator then sends no further Sign request. Or $`i`$ complained about the tag of $`l`$, which is a reply and not an abort. If no message convicts, the coordinator takes the first dispute in increasing order of $`i`$, then $`l`$, then $`j`$. Both parties sign a hash of the value that they hold. If the hashes differ, each sees the other's signature, and the honest one opens the pair key.

```text
cell(x) = le(RESIDUE, 1) || le(entry x of audited, 4) || rl  for x < 4,    le(TAG, 1) || le(min(i, l), 4) || ssid  for x = 4,
          le(TAG, 1) || le(max(i, l), 4) || ssid  for x = 5
Claim(l, x) = H("attest", [gid, le(pair(i, l), 4), cell(x), v]),   v = the first 48 bytes (x < 4) or 32 bytes (x >= 4) of F(kappa_il, cell(x))
Sound(l) = KeyId(kappa_il, i, l) is the identifier that public lists for i and l

Attest(hd, l, x):     x is one byte. Takes the record, and erases each state of the session
16  (V25) l is another party of S, and x < 6 (x >= 4 at L = 1)
17  a = Claim(l, x);   sig = signature on HK("attest", [gid, i, l, cell(x), a]) under the identity key,
    in the context rime/keygen/attest, with 32 fresh bytes as rnd
    form cell(x) and a = Claim(l, x) a second time;   abort unless Sound(l) holds and sig verifies on the second values
    keep (record, l, x);   send the second a and sig

Accuse(hd, a', sig):  takes what Attest kept
18  key = kappa_il;   (V26), run twice:  sig verifies under the identity key of l on HK("attest", [gid, l, i, cell(x), a']),
    a' differs from Claim(l, x), and then Sound(l) holds
19  abort unless KeyId(key, i, l) is the identifier that public lists for i and l;   send key
```

The repeated computations in steps 17 to 19 guard against a passing fault, which could otherwise make a party sign a false hash or open the key of another pair. They must read their inputs afresh. Each test takes $`i`$, $`l`$ and $`\kappa_{il}`$ from the memory that Claim reads, and step 19 reads $`l`$ there again after step 18.

The coordinator sends as $`x`$ the place of $`j`$ in audited, counted from 0, and for a complaint about $`l`$ the number of the tag that $`l`$ made, which is 4 if $`l \lt i`$ and 5 otherwise. If the two hashes are equal, it convicts each party whose seed, or whose disputed tag, does not give this hash, and if there is none, the party that complained. If they differ, it calls Accuse at both parties. It convicts a party whose reply is not a key with the listed identifier, and, given such a key, each party whose hash is wrong under it.

The two signed hashes, their cell and the key convince an outsider that runs Check on the recovery data, compares pid with the description that it trusts, and forms gid and sid from them. Without this comparison a stranger's own group convicts any party number.<sup>[measured](../code/calc/security/attacks-rime-names.py)</sup> The outsider reads the length of v from the first byte of the cell (48 bytes for RESIDUE, 32 for TAG, any other byte refused). It convicts only a party whose own signature verifies on this gid, pair and cell, and whose hash is wrong under a key with the identifier that public lists for this pair. ClearGroup::convicts in the crate and convicts in the reference make these tests. An honest party signs in the context attest only in Attest, and only on the value under a key with the listed identifier. On a trusted group its conviction therefore needs a forged signature or a collision of HK or KeyId.

Requests and replies of a dispute are in increasing order of the two parties. If a dispute convicts nobody, the suspects are the parties that were silent in it. Otherwise suspects and the list of parties are as in the open form. The form has no test Spread, so corrupt parties that alone hold long pieces can make sessions fail with nobody named.

## 6. Sizes

**Table 1.** Messages of a session, as request; reply, counted with the name of Offer and the frames of replies, and without ctx and msg. A padded attempt has $`b_p`$ = 1,920 or 2,560 bytes, and a response $`b_r = b n_1/8`$.

| Step | Bytes |
|-|-|
| Offer | 33; 128 |
| Commit | $`99 + 64T`$; $`192 + (b_p + 128)K'`$ |
| Reveal | $`97 + 64T + b_p K`$; $`304 + 224(T-1)`$, less $`192(T-1)`$ at $`L = 1`$ |
| Sign | $`64 + 48T + 32(T-1)`$; $`65 + \lceil K/4 \rceil`$, 48 an excuse, and in mode 0 $`b_r`$ a response; or 67 for a complaint |
| Respond | $`64 + \lceil K/8 \rceil`$; 64, and $`b_r`$ for each wanted attempt |
| Attest | 67; 4,755 |
| Accuse | 4,755; 96 |

## 7. What the caller must ensure

The duties of [section 10 of the main specification](rime.md#10-what-the-caller-must-ensure) hold, with three exceptions. The salt is never hedged, since the judge forms tk from its own salt. The rule on saved machines, which rests on the hedge, does not apply. Responses are sent unmasked. These duties are added.

- A party serves a handle only on the channel on which it made the offer, since co-signers see it in hds. The coordinator's channels are authenticated, and it runs a timer.
- The transport names the step of each request, since requests carry no kind: at 3 of 4 in mode 1 of suite 14 Attest and Respond have one length, and the two Respond requests of mode 1 share handle and step. Frames turn a handle of another key, a step taken for another and a stored reply to another request into silence. With no frame each convicts an honest party.<sup>[measured](../code/calc/security/attacks-rime-names.py)</sup>
- Seeds do not depend on the mode, and handles of different modes differ. So a party should also refuse a Commit whose next seeds equal those that it serves, as the crate does. This stops a source that always gives the same bytes.
- A state that is copied or raced after Offer, or one repeat of the fresh bytes of Offer, shows the whole share, since an audit in one session opens the seed of a nonce that answers in the other. The tags do not prevent this.<sup>[measured](../code/calc/security/randomness-rime-audits.py)</sup>
- Counted from Reveal, the timer that ends a record outlasts the coordinator's waits for Reveal, Sign, Attest and Accuse together, with its wait for the remote reply added in the schedule for two signers and its waits for both Respond calls in mode 1. The same holds for what Attest keeps.
- A signing process keeps the seed of the identity key, which here signs under a fourth context, "rime/keygen/attest".
- Residue, Nonce, Rule and Short run in constant time. Nonce seeds, nonces (with np, key, label, x and d), pair seeds and residues of live attempts, coin seeds with no excuse (with cp and the coin), blurs, private coins and responses that are not sent stay secret for ever.
- All signers must reach the same picks, since two carriers that answer different challenges show their piece mod 2. A residue that two builds compute differently, or that a fault sets to zero, shows the same. So Residue, Open, Steer and its scores are fixed as written, and an implementation must meet their vectors.
- An opened pair key unmasks all past and later responses of that pair in sessions with no third honest signer, which then show a piece mod 2, and its tags no longer bind. This is harmless if the partner is corrupt, and any cheater can force it. If the partner was only faulty, or ran code that computes disputed values differently, the key is weakened beside $`T - 1`$ corrupt parties. A party that sends a pair key reports this to its operator, and unless the partner is taken as corrupt the group should retire the signing key.
