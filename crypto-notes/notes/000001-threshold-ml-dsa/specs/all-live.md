# The all-live signer: specification

The key, the local test and the session of the all-live signer are specified here. In this signer, all $`N`$ parties sign together while as many as $`T-1`$ of them may be corrupt, and the resulting signature passes an unmodified ML-DSA-65 verifier. The theorem on these definitions has its proof in [proofs/all-live.md](../proofs/all-live.md). [proofs/glaze-committees.md](../proofs/glaze-committees.md), [proofs/masked-images.md](../proofs/masked-images.md), [proofs/rime-wider.md](../proofs/rime-wider.md), [Ogive's specification](ogive.md) and [specs/rime-wider.md](rime-wider.md) are built on them. An explanation of the design is in [its page](../ideas/test-split/all-live.md), and the code sits in [code/all-live](../code/all-live/README.md).

By a *copy* we mean a party that was cloned or reset, and by the *host*, the machine or program, with its store and all processes on that store, that runs a party.

## 1. Overview

The key is the sum of $`N`$ short *pieces*, with each party holding one, and any $`h = N-T+1`$ of the pieces are enough to hide it. A session needs every party. A trusted dealer draws the pieces. The note sketches [its use as a fast path](../ideas/test-split/all-live.md#use-as-a-fast-path-with-an-mpc-fallback) for a key that any $`T`$ parties can also use via MPC. Test vectors are in [code/all-live/vectors](../code/all-live/vectors/runs.txt).

| Step | Rounds | The coordinator sends to all | Each party replies |
|-|-|-|-|
| Commit | 1, before the message | a fresh name for the call | a digest, and $`K`$ rounded commitments under a pad |
| Reveal | 1 | all digests and the padded sum | the seed of its pad, for a message that its application approves |
| Flag | 1 | all seeds | one accept bit for each attempt |
| Respond | 1 | one or two attempts that all accepted | a masked response for each |

The session is modelled on that of [Rime](rime.md) and sends the accept bits before the responses. The main differences are these three:

- the key;
- the local test, which reads a table;
- the signer set, which is always all $`N`$ parties.

Differences extend to other rules, including the hashes, the heads of messages, the filter and the two-response limit (sections 2 and 6).

When a session ends without a signature, the coordinator starts a new one. A party aborts as soon as any of its checks (V1 to V9) fails. Each step consumes the state the previous step left behind, regardless of its outcome. A state names its group, by the hash gid of [section 4](#4-the-key), and its party and is accepted by no other signer.

## 2. Conventions

Notation, encodings and standard functions are those of [Rime's specification](rime.md#2-conventions). A stacked vector has 5 polynomials in its first part and 6 in its second. For stacked $`\bar{\mathbf{a}}`$ and $`\bar{\mathbf{b}}`$, wt(a, b) is the inner product of the first parts plus 32 times that of the second parts. Sample(V1, V2) is the sampler of [Rime's section 9](rime.md#9-the-accept-test-masks-and-the-sampler) with these variances. It reads 320 blocks of 136 bytes, and a step aborts if a draw fails. H(label, parts) is cSHAKE256 with an empty function name and the customization string "all-live/" followed by the label, on the parts one after the other. The row fixes the length of each part, apart from the last part of a reply's head. Parties, attempts and counters take two bytes.

## 3. Parameters

A *row* is named by three bytes: the kind of pieces (1 narrow, 2 stock), $`T`$ and $`N`$. A nonce has variance $`32V`$ in its first part and $`V`$ in its second. $`B = \mathit{bnd}/10^4`$ bounds the length of $`c`$ times a piece in deviations of the nonce. The table has $`m`$ cells in a unit, and $`p`$ is the chance that one test accepts.<sup>[computed](../code/calc/all-live/tables.py)</sup> A session has $`K`$ attempts. The column bits gives the bits that a commitment sends per coefficient, and hid is the deviation that steering reads.

| Pieces | $`T`$ of $`N`$ | $`V`$ | bnd | bits | hid | $`K`$ | $`m`$ | weights | dense | $`p`$ |
|-|-|-|-|-|-|-|-|-|-|-|
| narrow | 5 of 9 | 51,101,654 | 393 | 10 | 22,589 | 8 | 20 | 1, 2, 5 | 64 | 0.8060 |
| narrow | 7 of 10 | 48,613,225 | 443 | 10 | 23,283 | 17 | 20 | 1, 2, 2, 3, 6 | 64 | 0.7701 |
| narrow | 11 of 15 | 36,278,017 | 453 | 11 | 23,773 | 63 | 20 | 1, 1, 4, 4 | 54 | 0.7743 |
| narrow | 13 of 19 | 29,393,764 | 443 | 11 | 24,188 | 106 | 10 | 1, 1, 4, 4 | 34 | 0.7983 |
| narrow | 17 of 25 | 23,337,092 | 447 | 11 | 24,868 | 374 | 10 | 1, 1, 2, 4 | 30 | 0.8056 |
| stock | 3 of 5 | 96,523,268 | 715 | 10 | 22,596 | 13 | 20 | | | 0.6211 |
| stock | 4 of 7 | 74,581,976 | 798 | 10 | 23,691 | 40 | 20 | | | 0.6130 |
| stock | 5 of 9 | 62,471,038 | 863 | 11 | 23,976 | 129 | 20 | | | 0.6066 |
| stock | 7 of 10 | 59,559,441 | 989 | 11 | 24,690 | 805 | 20 | | | 0.5397 |

Each row has a table tab of $`20m + 2`$ integers from 0 to $`2^{63}`$, listed in [tables.rs](../code/all-live/src/tables.rs). The script [solve.py](../code/calc/all-live/solve.py) computes a table from the following inputs:

- $`B`$, $`m`$ and $`h`$;
- $`\gamma = 1 - V_0/V`$, rounded up to four places;
- the slope of the [proof's Table 1](../proofs/all-live.md#1-the-result), in thirty-seconds;
- the pair of weights that the script lists for the row.

As a check, the script rebuilds all nine tables to within $`2^{-40}`$ in each probability ([its output](../code/calc/all-live/solve.out)). The proof uses nothing about how a table was found. The table for each row is the one in tables.rs, fixed by the digest listed below, and an implementation takes it from there. All rows share the filter's bound 1,250 and $`V_0 = 2 \cdot 1183^2`$, which is the part of $`V`$ that the test of a piece holds in reserve.

Whether a response is released depends on every entry of the table, so an implementation MUST test its tables before it signs. None of the steps below does this.

When the tables are constants in the source, a test on the source from which the build is made meets this duty. Such a test does not detect faults in the build or in the machine. Against those, a host can hash the table that its party holds after each load. It then serves no step unless the digest equals the one listed for the row that the record names.

This hash does not detect faults in the code, faults after the load, or faults in the row's other numbers. A host can compare those numbers with the columns above; no call of the code returns weights or dense.

A test at load time also does not detect faults in the tables of Sample, and some faults at the dealer pass every load. For example, a one-bit fault in dense (64 to 0) leaves the key with no second part, and at narrow 5 of 9 all nine parties still load and sign. On [a variant with this fault](../code/experiments/attacks-earned/variants/side-all-live-dense-bit.toml), the record alone then yields a forgery. With the parameters as specified, the same solution forges nothing.<sup>[measured](../code/experiments/attacks-earned/tests/side_all_live_deals.rs)</sup>

The digests are 32 bytes of cSHAKE256 with the customization string `all-live/test`, computed on the entries at eight bytes each, low byte first.

| Pieces | $`T`$ of $`N`$ | Digest of tab |
|---|---|---|
| narrow | 5 of 9 | `2bf8208cc15fcb5c30280d6f132e9a83e2fb352e31c9d76e442fc2d1298df2b2` |
| narrow | 7 of 10 | `3746330ac17d2bf1a3a8c08e2828c431cdfcd3d84098b245b1cc318088c51bf9` |
| narrow | 11 of 15 | `4a88ac459e7883e8b9dde3855cfb94ae26446647c47b9d0cd8545cc2217b43ec` |
| narrow | 13 of 19 | `eb4f4c42e98faf52e3a3c0a77bcb3cdfb29c6ec2be909fe8a13ac118acbede13` |
| narrow | 17 of 25 | `587c1fbb409711831b52c4b3a0415cb22fad4b15ef0618c08e47cea7a0d723ae` |
| stock | 3 of 5 | `6139db626aaa9c769e4b71cf152458293a5ba792939e4d18181449c059238d8a` |
| stock | 4 of 7 | `3094fbeca70d1b4edff73e42ce26f748c3c271fac3a9bb840bf0f4f8729a4f3a` |
| stock | 5 of 9 | `e8adba1d2e3dc842fb1cfa655ab79b1aff03cdb544f660b81daf9507883b1319` |
| stock | 7 of 10 | `ca0995760dc1ae2623379d6830a4ef0e22d702cfa9f3f421adfc47215d655791` |

The other columns follow rules. hid $`= \lceil (N V + N\, 4^{23 - \text{bits}}/12)^{1/2} \rceil`$ is the deviation of what the summed commitment hides: $`N`$ second parts of nonces, and $`N`$ errors of cells $`2^{23-\text{bits}}`$ wide. $`K`$ is close to the mean number of attempts that it takes to find one that all parties accept and that fits the format, so that a session signs with chance 0.60 to 0.66.<sup>[computed](../code/calc/all-live/sessions.py)</sup>

## 4. The key

**Two kinds of pieces.** A *narrow* piece is short, and [the proof](../proofs/all-live.md#1-the-result) ends in MLWE on the sum of $`h`$ such pieces. In its first part a coefficient is half a sum of fair signs with the row's weights. In its second part it is a fair sign with chance dense/128, and else zero. A *stock* piece holds parts of ordinary secrets. Count the 2,816 coefficients through both parts from $`j = 0`$. Party $`i`$ draws coefficient $`j`$ uniformly from $`[-4, 4]`$ if $`(i + j) \bmod N \lt T`$, and else holds zero. So $`T`$ parties draw each coefficient, and any $`h`$ parties include one of them.

The test of a piece, Passes, bounds the shift under every challenge that the filter admits.

```text
Passes(x):
1  a = sum of x_l x_l* over the first part + 32 sum of x_l x_l* over the second part
2  room = 32 bnd^2 (V - V0) - 49 10^8 a_0
3  return room >= 0, room^2 >= 4 1250 10^16 (a_1^2 + ... + a_127^2), and each coefficient is in its range:
   half the sum of the weights and 1 (narrow), or 4 and 4 (stock)
```

**Dealing.** Party $`i`$ keeps a 64-byte seed of ML-KEM-1024, whose halves are the two inputs of KeyGen_internal in their order, and its key ek_i reaches the dealer unchanged. The dealer draws all it needs from 64 fresh bytes under the row and the keys. It puts dk = H("dealing", [bytes, row, ek_1 .. ek_N]), 64 bytes, and D(purpose, i, n) = H("deal", [dk, le(purpose, 1), i, n]).

```text
Deal(ek_1 .. ek_N):
1  check each ek_i (FIPS 203, 7.2), and that no two are equal;   rho = D(0, 0, 0), 32 bytes
2  x_i = the first draw n = 0 .. 31 from D(1, i, n) with Passes(x_i), or abort
   narrow: one byte a coefficient; in the first part bit e set gives weight e a plus sign;
           in the second part the value is 1 - 2 (bit 7) if bits 0 to 6 are below dense, else 0
   stock: ExpandS on 64 bytes, with zeros outside the party's coefficients. ExpandS reads 481 bytes a polynomial,
          the least bound of FIPS 204; if they run out (chance under 2^-256 a polynomial), 4 fills the rest and Passes judges the piece
3  k_ij = D(2, min(i, j), max(i, j)), 32 bytes; k_ii is the lasting key of party i
4  t = image of the sum of the x_i;   (t1, t0) = Power2Round(t);   head = row || pkEncode(rho, t1) || pack(4096 - t0, 13)
5  (ct, ss) = Encaps_internal(ek_i, the first 32 bytes of D(3, i, 0));   e = (pack(x_i + 7, 4) || k_i1 .. k_iN) xor H("parcel-pad", [ss])
   parcel_i = ct || e || H("parcel-tag", [ss, i, head, e]), 32 bytes
6  record = head || H("parcel", [parcel_i]), 32 bytes, for each i;   gid = H("group", [record]), 64 bytes
7  party i gets parcel_i || seal_i,   seal_i = H("record-tag", [k_ii, i, gid]), 32 bytes
```

If two keys are equal, the dealer aborts without naming anyone, since either holder may have copied the other. The record must reach all parties unchanged, and anyone may carry the parcels.

Party $`i`$ loads its parcel in three checks:

1. It checks its parcel against the digest at place $`i`$ (V1).
2. It decapsulates, checks the tag and then applies Passes (V2).
3. It checks the *seal* of step 7 against the record that it holds (V8).

A genuine parcel therefore loads only under its own record. Only party $`i`$ can check the seal, since the record does not cover it. A modified seal passes the digest check and is refused at the load.<sup>[measured](../code/experiments/attacks-earned/tests/side_all_live_deals.rs)</sup> A host therefore stores the string that loaded.

## 5. The local test

A party has a nonce y, a challenge c, three values g0, g1, g2 of variance $`2^{31}`$ and a 64-bit coin. Its *score* is the projection of the nonce on the shift, with a pad that brings its variance to 1. The loop counts the edges $`-10, -10 + 1/m, \dots, 10`$ that the score reaches, with no root and no division.

```text
Accept(y, c, g0, g1, g2, coin):
1  v = c x_i;   P = wt(y, v);   S = wt(v, v);   Z = 32 V;   pad = g0 + 2^14 g1 + 2^28 g2
2  left = pad |pad| m^2 Z (bnd^2 Z - 10^8 S)
3  cell = the number of j in 0 .. 20 m with left >= (2^31 + 2^59 + 2^87) gap |gap|,
   where gap = (j - 10 m) bnd Z - 10^4 m P
4  return 1 if (coin >> 1) < tab[cell], else 0
```

All inputs but c are secret. An implementation must meet every edge and every entry of the table, in time that does not depend on them. By Lemma 1 of the proof, $`\mathit{bnd}^2 Z - 10^8 S \gt 0`$ for a piece that passes and a challenge that the filter admits. Both sides of step 3 stay below $`2^{204}`$ in size.

## 6. A session

Cell, Open, Steer and Combine are those of [Rime's section 7](rime.md#7-from-commitments-to-a-challenge), with the row's hid, the filter's bound 1,250, and the row's number of bits. In Steer's first line, $`49 \cdot 2^{26}/12`$ is the variance that $`c\,\mathbf{t}_0`$ adds (49 values of $`\mathbf{t}_0`$, each spread evenly over $`2^{13}`$), and both searches reach 2.4 deviations (the factor 24 / 10). A short draw gives no abort, and, unlike in Rime, the filter does not count the terms of a challenge. SampleInBall reads 256 bytes and ExpandA 336 triples of bytes a polynomial. If these run out (chance under $`2^{-425}`$ for a challenge and $`2^{-542}`$ for a matrix), the challenge has fewer than 49 terms, and zeros fill the polynomial.<sup>[computed](../code/calc/all-live/constants.py)</sup> Steering reads $`\mathbf{t}_0`$ as the low part of $`2^{13}\mathbf{t}_1 + \mathbf{t}_0 \bmod q`$ by Power2Round, so a record whose $`\mathbf{t}_0`$ is not that of its $`\mathbf{t}`$ reads as the one that is.

Each request carries a head of 32 bytes before the values below, and each reply carries a head of 64 bytes.

The request of Commit consists of a head alone, which the coordinator draws afresh for each call. The heads of the later requests are 32 bytes of ssid, starting at offset 0 (Reveal), 16 (Flag) and 32 (Respond). A listener can therefore test a guess of the message, since the true message matches the head and another message does not.<sup>[measured](../code/experiments/attacks-earned/tests/side_all_live_sessions.rs)</sup>

A party sends sd only if the head of the request of Reveal matches the ssid that it formed, and it refuses a request of Flag or Respond whose head differs from its state's. These tests are (V9).

The head of party $`i`$'s reply is H("reply", [name, i, le(step, 1), asked]), 64 bytes, with the steps numbered 0 to 3. Here name is gid at Commit and ssid afterwards, and asked is the request of Commit, the list of Respond, or empty. The coordinator checks heads first and treats a reply under another head as silence.

Anyone can compute a head. A coordinator that files replies by their heads names honest party 3, while one that files them by link names nobody.<sup>[measured](../code/experiments/attacks-earned/tests/side_all_live_sessions.rs)</sup> The position of a reply is therefore taken from its link. The link authenticates each reply as a whole and carries nothing else.

```text
Cell(w) = (w + (w >> 10)) >> (23 - bits)
Open(sum, pads) = ((2 x + N) q >> (bits + 1)) mod q,   for x = (sum - sum of the pads) mod 2^bits
pad(j, sd, k) = H("commit-pad", [gid, j, sd, k]), 192 bits bytes, read as 1,536 values of bits bits

Commit(fresh), on 48 fresh bytes that serve once:
1  tk = H("token", [gid, i, k_ii, fresh]), 64 bytes;   sd = H("seed", [tk]), 48 bytes;   cm = H("commit", [gid, i, sd]), 64 bytes
2  y_k = Sample(32 V, V) on H("nonce", [tk, k]);   sw_k = (Cell(image of y_k) + pad(i, sd, k)) mod 2^bits,   for k = 0 .. K - 1
3  send cm || pack(sw_0 .. sw_(K-1), bits)

Reveal(cm_1 .. cm_N || sum):
1  (V3) ctx and msg come from the party's application, and ctx has at most 255 bytes;   (V4) cm_i = cm
2  mu as in FIPS 204;   ssid = H("session", [gid, mu, cm_1 .. cm_N, sum]), 64 bytes;   send sd

Flag(sd_1 .. sd_N):
1  (V5) H("commit", [gid, j, sd_j]) = cm_j for each j
2  pick_k = Steer(mu, Open(sum_k, pads of attempt k));   lb = H("label", [ssid, for each k: 1 || ctilde_k, or 49 zero bytes]), 64 bytes
3  g = the first parts of Sample(2^31, 1) on H("score-pad", [tk, lb, n]) for n = 0, 1, ..;   coins = H("coin", [tk, lb]), 8 K bytes
4  b_k = Accept(y_k, c_k, g[3k], g[3k+1], g[3k+2], coins_k), or 0 with no pick;   send pack(b_0 .. b_(K-1), 1)

Respond(one or two attempts k):
1  (V6) one or two numbers, which rise and are below K;   (V7) b_k = 1 for each
2  z = first part of y_k + c_k x_i, + mask(k_ij) for each j > i, - mask(k_ij) for each j < i, mod q;   send pack_q(z)
   mask(key) = H("mask", [key, lb, k]), ten bytes for each of 1,280 values, mod q
```

The sum is transmitted and hashed as pack(sum, bits). The coordinator processes a session as follows:

1. It adds the sw mod $`2^{\text{bits}}`$.
2. It checks each seed as in (V5).
3. It requests the first two attempts that all parties accept and that have a pick.
4. It adds the offset of the pick to the responses and runs Combine.

It steers only the attempts that it requests.

With an honest coordinator and authenticated links, a wrong length, seed or range under the correct head identifies its sender. A late or replayed reply, or a reply for another key, step or place, identifies nobody, up to a collision of 64 bytes ($`Q^2 2^{-513}`$ for $`Q`$ hash calls), since such a reply carries another head or is a genuine reply to an equal request. A cheater can produce such silence at no cost.

The shorter heads of requests can collide after about $`2^{128}`$ hash calls. A request of Flag or Respond can then consume a state of another session, and a party can send sd under an ssid other than the coordinator's. Signing then stops, which any cheater can also bring about. The coordinator names nobody, since the head of a reply hashes all of ssid.

A retry of Commit to some parties repeats the request, and the coordinator takes one reply from each party. A party never derives its 48 bytes from this request. If all five honest parties do so, four cheaters forge in the third session, while with one fresh source none of 21 pairs yields a solution.<sup>[measured](../code/experiments/attacks-earned/tests/side_all_live_sessions.rs)</sup>

A party names no other party. A wrong seed at (V5) is no evidence against its party, since the coordinator carries every value and checks each seed before it relays it. The abort gives the carrier as its reason, and accuses nobody (section 7). A wrong commitment, accept bit or response identifies nobody: 40 such sessions give no signature and name no party.<sup>[measured](../code/all-live/tests/sessions.rs)</sup>

## 7. What the caller must ensure

- The 64-byte seed of each party, the dealer's bytes and the bytes of Commit are uniform and secret. The bytes of Commit are fresh, and no state is copied or resumed, including when a party restarts. The caller holds each state and passes it to the next step, which takes it in one act and consumes it. Two steps that race on one state act as a copy.

  If all honest parties repeat their bytes, two signatures give the key. Alongside four cheaters, two released sums on one attempt give the key, in the fourth session.<sup>measured: [all nine repeat](../code/all-live/tests/sessions.rs), [four cheaters](../code/experiments/attacks-earned/tests/side_all_live_sessions.rs)</sup> A party that alone repeats its bytes leaks its piece, completely after about $`10^6`$ sessions at 17 of 25,<sup>measured, scaled: [the run](../code/experiments/attacks-earned/tests/side_all_live_leaks.rs), [its results](../code/experiments/attacks-earned/results/side-all-live-leaks.txt)</sup> and counts as corrupt.
- The application names the message that it approves (V3). Without an approval, a host does not call Reveal, since empty strings approve the empty message. Without approval, 7 of 12 sessions sign the empty message, and none do when the calling programs stay silent.<sup>[measured](../code/experiments/attacks-earned/tests/side_all_live_sessions.rs)</sup>

  An approval is given to one party of one group, so it names gid and the party's number. A host never files it under the public key, which a second group can copy. Alongside two cheaters, 9 of 12 sessions then sign a message approved for the other group, and none do when approvals are filed by gid and number.<sup>[measured](../code/experiments/attacks-earned/tests/side_all_live_deals.rs)</sup>

  A host with two keys takes the gid of a Commit from its link, and a party of another key is set aside by its head. One approved session can yield two signatures on its message, as 8 of 40 sessions do at stock 3 of 5. A request for three is refused, in 6 of 6 tries.<sup>[measured](../code/experiments/attacks-earned/tests/side_all_live_sessions.rs)</sup>
- The caller counts the sessions that a party binds at Reveal, signed or not, across all restarts and loads, and stops at $`2^{64}`$ for a key. Beyond that the bound grows quickly.
- Each honest party's encapsulation key reaches the dealer unchanged. A changed key gives that party's piece away: the piece opens under the changed key and completes the signing key.<sup>[measured](../code/experiments/attacks-earned/tests/side_all_live_deals.rs)</sup> That party then fails to load, so the key is released only if the party's load report is also forged on its link.

  A key enrolled for another deal counts as changed. The key is therefore sent in one authenticated string that names this dealer, the deal and the place, and so are the first record and each load report.

  The dealer draws the name of each deal afresh and gives it to each holder on its link before the holder enrols. A holder enrols once under a name. It files the seed under dealer, name and place, stores it before the key leaves, and never replaces it, since a name can recur.

  The dealer accepts a key or a report for a place only from the holder that its list names for that place. If neither link is checked, four cheaters hold a key that is released, and forge.<sup>[measured](../code/experiments/attacks-earned/tests/side_all_live_deals.rs)</sup>

  A deal keeps one list for its lifetime, this list is published with the key, and a change of holder requires a new deal. A report also names gid. It is sent only after seed, record, parcel and seal are stored and load from storage.
- The application names the party's number, and a seed serves one group, so a party decapsulates no ciphertext but its own. The tag of (V2) is a second safeguard. Without it, a calling program that loads modified parcels under false records, and shows which check refused them, would reveal the piece.

  On [a variant with no tag](../code/experiments/attacks-earned/variants/side-all-live-no-tag.toml) at stock 3 of 5, 9,672 such loads at three parties read all 2,304 drawn values of the first parts, and two cheaters forged.<sup>measured: [the run](../code/experiments/attacks-earned/tests/side_all_live_deals.rs), [its output](../code/experiments/attacks-earned/variants/side-all-live-no-tag.out)</sup> The seal refuses each of these loads at the latest, so reading the piece requires the reason for the refusal. An implementation that runs Passes before the tag and lets its result be observed has the same leak.<sup>sketch</sup>
- The record comes on an authenticated link from the dealer that the application names. All parties and the coordinator compare gid over a trusted channel before anyone approves or signs, and compare it with the stored gid at each load.

  Coordinator and parties use the same form of heads. A coordinator that reads 32-byte heads names a party that sends 64 bytes: on [a variant that reads the shorter heads](../code/experiments/attacks-earned/variants/side-all-live-short-heads.toml) it names party 1.<sup>[measured](../code/experiments/attacks-earned/tests/side_all_live_sessions.rs)</sup>

  A parcel that was dealt without a seal is not read, and no loader accepts both forms. No step adds a seal later, and a host never forms a seal itself, since a seal made on the record at hand checks nothing. A modified copy of the record then loads at all three honest places and signs under the key, with another gid.<sup>[measured](../code/experiments/attacks-earned/tests/side_all_live_deals.rs)</sup> With the seal as dealt, a modified copy of the record loads no genuine parcel (V8).<sup>[measured](../code/all-live/tests/link.rs)</sup>

  However, a stranger can deal a group of its own to a party's key, even under the true public key, and that record passes every check at any load. The party's seed then serves that group. Such a record loads under the true public key, and 12 sessions give no signature and name nobody. A calling program that compares the stored gid refuses it.<sup>[measured](../code/experiments/attacks-earned/tests/side_all_live_deals.rs)</sup>

  A cheater that does not confirm gid can choose among deals. The bound for the key in use is therefore that of the proof times the number of deals, which the application caps.

  A record names no holder and carries no signature. An outsider therefore obtains the public key from the dealer in one authenticated string, together with the list of holders, $`T`$, $`N`$ and the row.
- The key is released only after all $`N`$ parties have reported that their parcels load, since a single parcel that never loads ends the key. No step deals or seals again. A later loss of one party's seed, or of all genuine copies of its parcel or seal, therefore also ends the key at that party's next load.
- A state serves only the requester of its Commit, since another coordinator could use it under a standing approval. The other coordinator then signs in 8 of 12 sessions and the honest one in none. With states served by link, the figures are 0 and 9.<sup>[measured](../code/experiments/attacks-earned/tests/side_all_live_sessions.rs)</sup>

  A Commit needs no approval and holds $`K`$ nonces of 11 kB, up to 9 MB. A host therefore serves it only to requesters that it lists, bounds the number of states for each requester above the stock that it keeps, and drops old states, which is safe at any time.

  A host finds a state by the link of its Commit, the party's number and the head, and a Committed state by its digest at its place. The lookup must be exact because a wrong state is consumed: an old request handed to the newest state stops 12 of 12 sessions.<sup>[measured](../code/experiments/attacks-earned/tests/side_all_live_sessions.rs)</sup> A refusal accuses nobody, and a retry of Commit after a lost reply can lead to a refusal with no value changed.
- Steps on secrets run in constant time, as in [Rime's section 10](rime.md#10-what-the-caller-must-ensure). Cells, sd and the pads of commitments are secret until Reveal, and accept bits until they are sent. All other secrets of a party remain secret permanently, among them tk, nonces, the pads of scores, coins, pair keys and masks.

  A response without its masks, or under masks that were used before, shows that party on its own, outside the sum of all honest responses that the proof covers. Under one mask, two responses differ by a short vector. With the pair keys read, 64 responses reveal the image of the piece to within 135.<sup>measured: [a variant with one mask](../code/experiments/attacks-earned/variants/side-all-live-one-mask.toml), [sessions](../code/experiments/attacks-earned/tests/side_all_live_sessions.rs), [leaks](../code/experiments/attacks-earned/tests/side_all_live_leaks.rs), [the party's unit test](../code/all-live/tests/unit/party.rs)</sup>
- When Deal ends, the dealer erases its bytes, dk and every secret derived from them, including when the deal aborts or is dropped. A new deal uses new bytes and new seeds from all parties. Since dk reads the row and the keys, the same bytes give another key to another list.<sup>[measured](../code/all-live/tests/redeal.rs)</sup>

  On [a variant whose dk leaves out the keys](../code/experiments/attacks-earned/variants/side-all-live-second-deal.toml), a second deal on the same bytes gives the same key, pieces and pair keys to whoever now holds each place. Six cheaters of ten that hold places 1 to 6 in one deal and 5 to 10 in the next then forge at narrow 7 of 10. As specified, or with new bytes, they do not.<sup>[measured](../code/experiments/attacks-earned/tests/side_all_live_deals.rs)</sup>

  No piece is dealt twice, and no new pieces are drawn for the same key.
