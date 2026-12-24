# Rime in one round with no stamp: specification

Suite 13, in the form plain-87, is specified here. It modifies the stamped form of [section 8 of the specification of variants](rime-variants.md#8-one-round-after-the-message) and uses its notation and functions. Both forms are argued for in [the page on one round](../ideas/test-split/one-round.md#one-round-rime-with-and-without-a-stamp); for this form that argument is a sketch against classical hash queries. Implementations are in the [Python reference](../code/rime/reference/plain.py) and the [Rust crate](../code/rime/src/once.rs).

## 1. Differences from the stamped form

The stamped form puts the digest of a batch into the context string, because an argument against quantum queries needs $`\mu`$ to name the batch. An argument against classical queries does not. The plain form therefore drops the stamp and the round Bind. It has one round before the message and one after, and it gives an ordinary ML-DSA-87 signature of 4,627 bytes under any context of up to 255 bytes.

| | stamped (suite 10) | plain (suite 13) |
|-|-|-|
| rounds before the message; after it | 2; 1 | 1; 1 |
| context | 66 bytes of stamp, then at most 189 | any |
| what the coordinator varies | a counter in the stamp | a string of 32 bytes beside $`\mu`$ |
| bits that a content must pass | 8 | 17 |
| challenge inputs of an attempt | 1 | 16 |
| hash queries in the sketched argument | classical and quantum | classical |

Key generation, shares, masks, Accept and Combine are those of suite 6. The key check, Vec, Digits, Fresh, Picks and Narrow are those of the stamped form, where Digits and Fresh read the function Stream of section 3. As in suites 6 and 10, the key has the format of ML-DSA-87 and lower security: it is not a category 5 key. Check and (V1) refuse all option bits with this suite, so its key generation has no locks ([section 1 of the variants](rime-variants.md#1-which-variants-are-there)).

## 2. Parameters

The rows have the fields of suite 10, and [one_round.py](../code/calc/rime/one_round.py) checks them.

```text
suite 13:  T N vp1 vp2 K V hid lnMZ nom lam off nb | filter vx1 vx2 vc1 vc2 bases
2 2 261 112 6 127079525 18957 1734544019 1820000 99159 1459618 4 | 2048 965922633 26831194 17589 484 7 9 9
2 3 261 112 6 145547650 19110 8626108532 9097000 85692 1573913 6 | 2048 1120572410 17508954 23480 380 7 7 9
2 4 277 112 7 131618574 19214 9059401214 10960000 104020 1579156 6 | 2048 978667521 27185219 17602 484 7 9 9
2 5 295 112 7 148281719 19297 10407526118 12840000 89834 1579156 6 | 2048 1164528110 18195762 23843 385 7 7 9
2 6 311 112 8 133605194 19395 10639847360 14730000 108076 1584399 6 | 2048 1022313081 28397595 17900 492 7 9 9
2 7 325 112 8 141548374 19473 11636227548 16620000 93727 1584504 6 | 2048 894938943 24859425 18215 501 7 7 9
2 8 277 112 9 134328032 19539 11904085719 18270000 112779 1581253 6 | 2048 1083045298 30084601 18298 504 7 9 9
3 3 261 112 11 81248826 19710 1408399650 1820000 122439 1460038 4 | 2048 1598398870 24974992 25636 413 7 9 9
3 4 311 112 15 82168445 20012 7319170673 11050000 137672 1585447 6 | 2048 1762729829 27542663 26556 428 7 9 9
3 5 295 112 20 81845302 20280 78242118235 139400000 155805 1586811 8 | 2048 1968199337 30753124 27839 448 7 9 9
4 4 261 112 17 71668357 20336 1343925031 1820000 56615 1485833 4 | 2048 567681091 15768929 19884 548 5 5 5 5
4 5 295 112 28 79631170 20813 7850282818 12840000 69487 1591739 6 | 2048 910538360 14227172 28312 455 5 5 5 5
```

Steer moves up to four coefficients. In line 6 it takes the four places of largest $`\lvert \mathit{off} \rvert`$, and in line 8 it runs the choices 0 to 15, with bits $`b`$ = 0 to 3 and the row's filter bound.

## 3. The session

Offer and Commit are those of the stamped form. The seed sd is never sent, and cm serves only as a fresh label of the commitment. There is no Bind, and Sign takes the state that Commit left.

```text
Sign(hd, cm_l for l in S, total, bind, length of ctx, ctx, msg):      bind has 32 bytes, and ctx at most 255
        total = pack(sum of hi mod 1023, 10) || pack(sum of col mod 261888, 18)
 1  (V12) on the lengths;   (V13)
 2  mu as in FIPS 204, for the context ctx;   dg = H("batch", [gid, S, (the joined cm_l) || total, mu])
 3  (ssid, d_0, ..., d_(K-1)) = Content(dg, bind);   (V22) the content passes.   (V14)
 4  lines 9 to 11 of the stamped Sign

Stream(f, j, size) = H("content", [dg, bind || le(f, 1) || le(j, 2)], size)
Content:   ssid = Stream(0, 0, 64);   d_j = Digits(j)
           it passes if ssid[0..4], read as an integer, is a multiple of 2^17, and Narrow(d_0, ..., d_(K-1)) holds
```

The coin of line 9 of the stamped Sign, which stops one token in 4,096, is read after all checks and the approval, and a signer must obey it. The duties of the main specification that approve a Reveal or count the sessions that a party binds, those of [Table C](../proofs/rime.md#9-inputs-under-copies-and-at-the-host) among them, apply to this Sign. Once line 3 has passed, and before the reply is stored or leaves, the host marks the use of the approval and tests and raises its count of sessions, in a store that no restart or restore lowers.

Once the coordinator has the message, it draws 32 fresh bytes as bind, independently of the salts of Commit. It counts the last eight bytes up, as an integer mod $`2^{64}`$, until the content passes. The crate gives the batch up after $`2^{26}`$ trials. Each trial is one hash of 179 bytes, and Narrow runs only when the 17 bits are zero. Nearly all digits pass Narrow (98 and 97% of 60 draws at 2 of 3 and 4 of 5<sup>[measured](../code/calc/rime/one_round.py)</sup>), so the search takes about $`2^{17}`$ trials.

Since bind is fresh, only the coordinator can know the digits before the request. Any other party that chooses the message therefore cannot search for one on which the batch fails more often.

## 4. Sizes

**Table 1.** Messages of a session, with lengths in bytes.

| Step | Coordinator to party | Party to coordinator |
|-|-|-|
| Commit | hd, salt, $`S`$ (98) | cm, commitment, the next hd ($`128 + 2560K + 4608m`$) |
| Sign | hd, list, total, bind, length of ctx ($`97 + 64T + 2560K + 4608m`$), ctx, msg | flags ($`\lceil K/8 \rceil`$), and 5,152 for each set flag |

Here total travels with the message, while the stamped form sends it ahead. A coordinator may also deliver the list of digests and total ahead, as soon as it has all commitments, and leave them out of the Sign request. Neither the reference nor the crate implements this delivery. It obeys these rules:

- The party accepts the delivery once, at its exact length, and only from the requester of the Commit. It takes the state and puts it back with the two values in one atomic act, as a step does (V11).
- The delivery draws no reply, and it changes nothing if no state waits for Sign.
- The transport names the form of each Sign request. On a short request the party reads the kept values in place of the missing ones, and aborts if it has none. (V12) and (V13) still run at Sign.

## 5. What the caller must ensure

The duties of [section 10 of the main specification](rime.md#10-what-the-caller-must-ensure) hold, with Sign in the place of Reveal. The form has no bound sessions, and no bound under copies is claimed for it, also under the rule on saved machines.

- Nonces, free parts and columns are erased with the state and stay secret for ever. Once the first parts of a signer's columns are read, also after the session, the digits bind nothing: beside $`T - 1`$ corrupt signers, a search on challenges forges in about $`2^{138}`$ steps with one token and $`2^{120}`$ with three.<sup>[computed](../code/calc/security/randomness-rime-columns.py), and measured on a reduced set of challenges</sup>
- A refusal shows neither its reason nor its time: [the theorem on the order of tests](../proofs/order-of-tests.md#2-the-rule-and-the-theorem) covers suites 1 to 8, 11 and 12 alone.
- The test against passing faults is not defined for this form ([Table D](../proofs/rime.md#9-inputs-under-copies-and-at-the-host)).
- A state answers one Sign. At the median, at most four to seven answers on one token give the share, and three do so with probability at least 0.36 at 4 of 5. Two answers already leak: beside $`T - 1`$ corrupt signers, $`2^{17.4}`$ to $`2^{20.8}`$ tokens that are used twice give a share.<sup>[computed](../code/calc/security/randomness-rime-once-counts.py)</sup>
