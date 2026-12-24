# Rime: specification of the variants

Other specifications and proofs build on four parts of Rime, and this file specifies them: the ML-DSA-87 parameter set (section 2), Gaussian pieces (section 3), keys from seeds with repair of a lost share (section 4), and estimates of the share (section 5). Section 6 specifies the open form, section 7 signing by two signers with one round saved, section 8 the stamped form, which signs in one round after the message, and section 9 the sizes of messages. The file also contains the parameter rows of suites 2 to 12. Three further forms have files of their own: [one round with no stamp](rime-one-round-plain.md) (suite 13), [clear Rime](rime-clear.md) (suites 14 and 16) and [shaped nonces](rime-shaped.md) (suites 15 and 17 to 19). The notation, functions and checks used here are defined in [the main specification](rime.md).

This file is a dependency of the Glaze specifications [glaze-centred.md](glaze-centred.md), [glaze-groups.md](glaze-groups.md) and [glaze-keygen.md](glaze-keygen.md), and of the proofs [glaze-centred.md](../proofs/glaze-centred.md), [glaze-committees.md](../proofs/glaze-committees.md), [glaze-joined.md](../proofs/glaze-joined.md), [rime-capped.md](../proofs/rime-capped.md) and [rime-variants.md](../proofs/rime-variants.md). The claims about suites 3 to 9, 11 and 12 are stated in [proofs/rime-variants.md](../proofs/rime-variants.md), which also proves them, and [proofs/rime-names.md](../proofs/rime-names.md) treats the naming of cheaters in suite 9. Lean has bounds for suites 9 and 10: [forgery](../lean/Rime/Main.lean#L60 "Rime.openFormForgery") and [framing](../lean/Rime/Main.lean#L63 "Rime.noFraming") for the open form, and [a static bound in the inner game](../lean/ties/Refine/RimeStamped/Main.lean#L14 "Rime.Mldsa87.StampedTie.refines") for the stamped form, in which five solvers run a sampler that has no program ([limits](../lean/TIES.md#rime-one-round-after-the-message)). The two bounds on forgery take the identity keys in a game in which the forger names the signer's randomness. This asks more than EUF-CMA and needs no premise on how often the signer gives up ([bounds](../lean/BOUNDS.md#s14)). The games read at most 256 bytes for a challenge, the code's limit, and keep a lighter one where these run out ([suite 9](../lean/BOUNDS.md#s3), [suite 10](../lean/BOUNDS.md#s12)). The claims on the code of the stamped form take as a premise that each call of ML-KEM returns, since its sampling loop has no bound and is not translated ([premise](../lean/BOUNDS.md#s69)). The programs in [code/calc/rime](../code/calc/rime) fit the rows on stock pieces, and [variant_constants.py](../code/calc/rime/variant_constants.py) checks the rows of suites 3 to 8, 11 and 12 against the bounds of the proofs. [open_names.py](../code/calc/rime/open_names.py) computes the cost of rejection on the rows of suite 9, and [one_round.py](../code/calc/rime/one_round.py) checks the conditions on those of suite 10.

## 1. Which variants are there?

The suite byte selects a form and a parameter table, and the form determines the prefix of H. A key belongs to one suite for its whole life. Suites 1 and 2 are defined in the main specification.

**Table 1.** The suites. Rounds are counted after the message is known, for one session.

| Suite | Form | Pieces | Sizes | Rounds | What it buys | What it costs | Section |
|-|-|-|-|-|-|-|-|
| 3, 4 | masked-87, flags-87 | stock | $`N \le 5`$; suite 4 also some sizes up to $`N = 10`$ | 2, 3 | fewer attempts, and fewer bytes from $`T = 3`$ | signatures of 4,627 bytes | 2 |
| 5 | masked-65 | Gaussian | $`N \le 5`$ | 2 | fewer attempts than suite 1 | its own MLWE instance | 3 |
| 6 | masked-87 | Gaussian, narrow | $`N \le 8`$ | 2 | fewer attempts than suite 3 | its own MLWE instance, weaker than the format suggests | 2, 3 |
| 11, 12 | flags-65, flags-87 | stock | those of suites 2 and 4 with $`N \gt T`$ | 3 | repair of a lost share | helpers must authenticate the new device | 2, 4 |
| 7 | flags-65 | Gaussian, with estimates | up to 7 of 10 | 3 | larger groups, repair | MLWE on a grid | 3, 4, 5 |
| 8 | flags-87 | Gaussian, narrow, with estimates | up to 7 of 10 | 3 | the fewest bytes at large sizes | those of suites 6 and 7 | 2 to 5 |
| 9 | open-65 | Gaussian | $`N \le 5`$ | 2 | the coordinator can test each response alone | its own MLWE instance, more bytes than suite 5, and Commit names the signers | 3, 6 |
| 10 | stamped-87 | Gaussian, narrow | $`N \le 5`$, not 5 of 5 | 1 | one round | large commitments, 66 bytes of the context | 2, 3, 8 |

In (V1) and in Check, the suite byte modulo 32 must name a suite that has a row for $`T`$ and $`N`$. The option bits of the main specification apply to suites 1 to 8, 11 and 12, and among these wanted attempts apply only to suites 1, 3, 5 and 6. [Shaped Rime](rime-shaped.md#1-suites-and-rows) gives the bits of suites 15 and 17 to 19. Check and (V1) refuse every other combination of suite and bits. Suites 9, 10, 13, 14 and 16 therefore have no locks. In these suites, let $`f`$ count all parties that are ever corrupted. Then $`f \ge N - T + 1`$ corrupt parties can plant a key if the runs of the $`T - f`$ honest parties with the lowest numbers are cloned or repeated.<sup>[measured](../code/calc/security/randomness-rime-audits.py) at 3 of 4, for a cloned run</sup>

The length test of (V12) applies at every step, and a state keeps whatever later steps read. Parameter rows are printed as lines of integers, with the column names of Table 1 of the main specification. Values are unscaled unless a section says otherwise, and off is printed with its sign.

## 2. The ML-DSA-87 parameter set

The protocol is unchanged. Table 2 lists the constants that depend on the parameter set. A public key has 2,592 bytes and a signature 4,627 bytes. Identity keys and ML-KEM-1024 are unchanged.

**Table 2.** What depends on the parameter set.

| Place | ML-DSA-65 | ML-DSA-87 |
|-|-|-|
| $`(k, \ell)`$; coefficients in the two parts | (6, 5); 1,280 and 1,536 | (8, 7); 1,792 and 2,048 |
| $`\eta`$, $`\tau`$, $`\beta`$, $`\omega`$; bytes of $`\tilde{c}`$, and of the zero string for no pick | 4, 49, 196, 55; 48 | 2, 60, 120, 75; 64 |
| polynomials in the first part and in all (Piece, line 2 of KeyCheck) | 5 of 11 | 7 of 15 |
| KeyCheck: constants of lines 4 and 6 | 49; 112896, 4 | 60; 208860, 5 |
| LogMGF: first value of $`i`$ | 49 | 60 |
| Filter bound | 2048 | 3042 |
| Sample: lanes, lanes of the first part, blocks of F a string | 44, 20, 5 | 60, 28, 7 |
| Sample: counters of F for string $`i`$ | $`5i`$ to $`5i + 4`$ | $`7i`$ to $`7i + 6`$ |
| Sample: offsets of sign, hi, the three pools, the fair bits | 352, 396, 1980, 2040, 2143, 2289 | 480, 540, 2700, 2760, 2879, 3057 |
| Sample: values; bound on its failure | 2,816; $`2^{-120}`$ | 3,840; $`2^{-119}`$ |
| Mask: values | 1,280 | 1,792 |
| bytes of an image; a response; a padded attempt | 4,416; 3,680; 1,920 | 5,888; 5,152; 2,560 |

For $`G`$ lanes the offsets are $`8G`$, $`9G`$, $`45G`$, $`45G + 60`$, $`46G + 119`$ and $`48G + 177`$, and idx and hi have the stride $`G`$. With $`G_1`$ lanes in the first part, fair bit r of lane p is bit $`48G + 177 + p + G_1 r`$ if $`p \lt G_1`$, and else bit $`48G + 177 + G_1 F_1 + (p - G_1) + (G - G_1) r`$. CUT gains eleven entries at its end: 334 331 328 325 322 320 317 314 312 309 306. Steer reads $`\tau`$ in line 1, and its offset has $`\ell - 2`$ zero polynomials.

Suites 3 and 4 draw a piece as an ML-DSA-87 secret key: 15 polynomials, with $`\eta = 2`$ in CoeffFromHalfByte. The two suites differ only in $`K`$.

```text
suites 3, 4:  T N K(3) K(4) V hid lnMZ nom tilt off nb
2 2 9 4 194400000 19999 4255000000 8484000 32 -35083440358 4
2 3 10 5 199400000 20248 19470000000 42420000 32 -35750234031 5
2 4 11 5 201900000 20371 21630000000 50900000 32 -36238786560 6
2 5 12 5 204500000 20498 23620000000 59390000 32 -36509369500 6
3 3 18 7 139600000 20870 3651000000 8484000 32 -35197256991 4
3 4 25 10 144900000 21247 18540000000 50900000 32 -36213016757 6
3 5 35 14 146700000 21374 201900000000 644800000 32 -36939939972 8
4 4 38 15 111300000 21623 3301000000 8484000 32 -35304631174 4
4 5 76 28 116700000 22117 18350000000 59390000 32 -36626407359 6
5 5 86 32 93400000 22247 3061000000 8484000 32 -35337917170 4
```

With accept bits first, stock pieces also serve some groups of more than five parties. The rows below extend suites 2 and 4 and, where $`N \gt T`$, suites 11 and 12.

```text
suite 2:  T N K V hid lnMZ nom tilt off nb
2 6 8 233600000 21872 39350000000 164800000 32 -31454192993 7
2 8 10 236400000 21999 44540000000 206000000 32 -31663572648 8
3 6 41 174500000 23243 377200000000 2101000000 30 -29621315699 9
3 7 63 178400000 23494 439600000000 2719000000 30 -30119531906 10
3 8 97 182400000 23748 503400000000 3419000000 28 -27693949125 10
4 6 206 139900000 24124 346000000000 2101000000 30 -29630979376 9
4 7 628 144400000 24494 1773000000000 12790000000 30 -30091614618 11
5 6 447 114400000 24494 29290000000 158200000 30 -30614526886 7
6 6 276 93400000 24371 4539000000 19770000 34 -33851858486 5

suite 4
2 6 6 204500000 20498 25090000000 67870000 32 -36703716770 6
2 8 6 207100000 20624 28340000000 84840000 30 -34354369659 7
2 10 7 209600000 20745 31300000000 101800000 32 -36980742161 7
3 6 18 150200000 21618 235500000000 865300000 30 -34570191766 8
3 7 24 155700000 21997 275000000000 1120000000 30 -34857954575 9
3 8 32 157500000 22119 313200000000 1409000000 28 -32428076827 9
3 10 57 161200000 22369 387300000000 2087000000 30 -34892314313 10
4 6 56 120900000 22493 214600000000 865300000 32 -37204080460 8
4 7 120 123700000 22741 1088000000000 5269000000 30 -34801046258 10
4 8 277 129500000 23245 1359000000000 7635000000 30 -35042638169 11
4 9 672 133900000 23621 1652000000000 10640000000 30 -35084514100 11
5 6 98 99000000 22868 18200000000 67870000 32 -36892695331 6
5 7 395 103600000 23365 233500000000 1120000000 30 -34933116503 9
6 6 71 80600000 22741 2840000000 8484000 32 -35372276909 4
6 7 453 86400000 23493 18460000000 76350000 32 -37135360984 6
7 7 180 71600000 23245 2713000000 8484000 32 -35420595291 4
8 8 489 64100000 23612 2602000000 8484000 32 -35440996385 4
```

## 3. Gaussian pieces

The verifier allows far more room for $`\mathbf{z}`$ than for the noise absorbed by the hints. A piece with a wider first part and a narrower second part than a stock key therefore needs fewer attempts. Suites 5 to 10 and 13 draw pieces with the Gaussian sampler at variances vp1/256 and vp2/256. At $`N = T`$ the piece is the share, and its dealer redraws until the key check passes.

```text
Piece(seed, sid, U):
1  key = H("piece/key", [seed, sid, U], 32)
2  for r = 0 to 63:
3      x = Sample(key, PIECE, H("piece", [sid, U, le(r, 1)]), vp1/256, vp2/256)
4      if x failed: return failure
5      if N > T or KeyCheck(Scale(x)): return x
6  return failure

suite 5:  T N vp1 vp2 K V hid lnMZ nom tilt off nb
2 2 14689 557 9 210000000 20765 4565000000 8840000 36 -40888982674 6
2 3 13998 552 10 213400000 20928 20830000000 43120000 34 -40361934214 7
2 4 13852 552 11 216100000 21057 23010000000 51530000 34 -40579990539 7
2 5 13994 571 12 218400000 21166 25370000000 61610000 34 -40688733096 7
3 3 14270 557 17 151400000 21702 3894000000 8737000 36 -40901049006 6
3 4 14109 588 25 156700000 22065 20290000000 53940000 34 -40536916440 7
3 5 16377 599 37 161800000 22409 230200000000 733300000 34 -40936507709 9
4 4 14052 557 36 120600000 22467 3502000000 8683000 36 -40897845931 6
4 5 16377 599 83 127300000 23056 20820000000 67540000 34 -40642490976 7
5 5 14306 581 81 101200000 23108 3289000000 8972000 36 -40619952429 6
```

In suites 6, 8, 10 and 13, the piece that $`T - 1`$ parties lack is narrower than an ML-DSA-87 key (in suite 8, given the estimates). The resulting key has the format of ML-DSA-87 but lower security, and is not a category 5 key.<sup>[estimated](../security/margins.md#instances)</sup>

```text
suite 6:  the columns of suite 5
2 2 261 112 5 174100000 18957 1805000000 1820000 36 -40703248438 4
2 3 261 112 5 177000000 19110 8408000000 9097000 32 -38780684370 6
2 4 277 112 6 179000000 19214 9317000000 10960000 30 -36177957332 6
2 5 295 112 6 180600000 19297 10140000000 12840000 30 -36128587665 6
2 6 311 112 6 182500000 19395 10920000000 14730000 30 -36095951469 6
2 7 325 112 7 184000000 19473 11700000000 16620000 30 -36208172080 6
2 8 277 112 7 185300000 19539 12440000000 18270000 30 -36469300447 6
3 3 261 112 8 123900000 19710 1545000000 1820000 36 -40782443536 4
3 4 311 112 9 127900000 20012 7996000000 11050000 32 -38747357024 6
3 5 295 112 11 131500000 20280 87530000000 139400000 30 -36355353544 8
3 6 331 112 14 134300000 20486 103600000000 188600000 30 -36526852306 8
3 7 365 112 16 136900000 20676 119700000000 246000000 30 -36447517579 8
3 8 397 112 19 139400000 20856 136500000000 311600000 30 -36565108714 8
4 4 261 112 12 97800000 20336 1385000000 1820000 36 -40808813999 4
4 5 295 112 17 102700000 20813 7873000000 12840000 30 -36272622955 6
4 6 360 112 26 106600000 21184 93470000000 189900000 30 -36494399004 8
4 7 423 112 38 110500000 21549 476100000000 1173000000 30 -36509402555 9
4 8 484 112 59 114000000 21872 590300000000 1722000000 30 -36578015541 9
5 5 261 112 18 81600000 20880 1274000000 1820000 36 -40824539514 4
5 6 331 112 34 86800000 21493 7880000000 14800000 30 -36490530516 6
5 7 423 112 69 91600000 22045 100600000000 249200000 32 -39096465073 8
5 8 517 112 157 95900000 22527 552000000000 1735000000 30 -36730946847 9
6 6 272 112 28 70500000 21367 1194000000 1825000 36 -40791763743 4
6 7 365 112 74 76100000 22139 7922000000 16770000 32 -38969560528 6
6 8 484 112 240 81300000 22833 109200000000 317600000 32 -39318032121 8
7 7 284 112 44 62400000 21816 1133000000 1830000 36 -40793714062 4
7 8 397 112 180 68300000 22743 8068000000 18770000 30 -36491189131 6
8 8 295 112 72 56200000 22234 1084000000 1834000 36 -40780604840 4
```

## 4. Keys from seeds, and repair

In suites 7, 8, 11 and 12 all keys of F are derived from the seeds of the pieces. A party's whole state is then a set of seeds, and any $`T`$ other parties together hold all of them. This requires $`N \gt T`$, so that any two parties share a piece. Suites 11 and 12 use the rows of suites 2 and 4 with $`N \gt T`$, and (V1) refuses $`N = T`$, where each pair key would be a hash of public values. With the option of bound sessions, all four suites take its locks, and Theorem 5, on copied or repeated runs of key generation, holds for them provided the repair duties below are kept under all gids on the description ([Theorem D](../proofs/resets-rime.md#5-keys-from-seeds)).

Key generation has no root, and the private messages carry no pair keys. A dealer lists an identifier for each seed in place of the key identifiers. Let common($`i`$, $`l`$) be the sets $`U`$ that contain neither $`i`$ nor $`l`$, in increasing order. Thus common($`i`$, $`i`$) lists the pieces that $`i`$ holds.

```text
SeedId(seed, sid, U) = the last 64 bytes of H("piece/key", [seed, sid, U], 96)
Key(i, l) = H("pair", [sid, the set {i, l}, seed_U for each U in common(i, l), one part each], 32)

step 3   the digest of the coin has 96 bytes: H("dkg/coin", [pid, i, coin], 96), and (V4) compares all of them
step 14  entry = tag_l for l > i || SeedId(seed_U, sid, U) for each U that i deals || hidden
step 19  public = rho || sid || the seed identifiers of parties 1 to N || pack_q(t_U) for all U
step 20  secret = seed_U for all held U
Load     (V8) Each held seed has the identifier that public lists, and its piece has the listed image.
         Then kappa_i = Key(i, i), kappa_il = Key(i, l) for each other l, and (V9) follows.
```

For repair, a party $`p`$ that has lost its seed draws a new seed on a new device. Each *helper* sends it the seeds that the two share, encrypted under ML-KEM. No step draws fresh randomness, so a repeated call produces the same bytes.

Faults are outside the model of the proof. A message formed on a wiped seed of the helper reveals the seeds it contains, and so does a message formed on wiped seeds of pieces next to a sound one, since both use one pad ([measured](../code/calc/security/attacks-rime-repair.py)). For an honest $`p`$ this gives $`T - 1`$ corrupt parties the key, without any wrong confirmation. A helper therefore keeps the mac of the box that it opened, and (V27) checks its seeds against this mac and forms the message twice. Without faults the check always passes, so the proof does not depend on it.

The check does not catch every fault. It misses a lasting or transient fault in ek or $`p`$. It misses one that affects both runs identically, such as a fault in a table of ML-KEM or in the code: one transient fault that clears the helper's own seed for both runs gives the key ([measured](../code/experiments/attacks-general/tests/guards_helper.rs) on the compiled crate). It misses a fault that skips the check, and one that comes after it ([measured](../code/calc/security/attacks-rime-repair.py) for ek, $`p`$, both runs and a skip, on the reference program; the crate tests ek again where it encapsulates, so it stops on a fault that leaves ek [blank](definitions.md#blank-keys)). Its verdict reveals whether a fault changed a secret, so repeated faults on single bits read out the seeds ([measured](../code/calc/security/attacks-rime-repair.py): 256 calls give a seed and the key). The host therefore stops helping after a failed (V27) until a person clears it. It keeps one record on disk for all processes of the party, and the record survives a crash, restart or restore. It refuses a call while the record stands, and otherwise writes it, in one act after the confirmation and before the rest of the call. It removes the record only after the call that wrote it has produced a message, or a refusal before step 2. A record that a crash left with no verdict also waits for a person. Each failure still reveals about two bits (1.97 bits, 130 failures in 256 calls, [measured](../code/calc/security/attacks-rime-repair.py)), and no count bounds the number of clearings. Recover and Load reveal such verdicts and write no record.

Several keys can share one pid, so the owner also compares the gid shown by the new device with the one the group has published. Request accepts the confirmed data of any run on pid, including a run the group has retired, and only this comparison detects it. The new device therefore takes the published gid and refuses data under any other.

```text
Coins(seed, i, ek) = HK("repair", [seed, gid, i, p, ek])
Wrap(key, i, ct, x) = x xor HK("pad", [HK("wrap", [key, gid, i, p, ct])], length of x)

Request (new device):  abort unless the confirmed data are valid for the pid that the owner trusts (Check and all N acknowledgements); take their gid, and abort unless it is the published one;
                       (ek, dk) = ML-KEM.KeyGen_internal(Coins(new seed, 0, empty string), as two halves);  show gid, p, ek

Help (helper i other than p, on its own seed):
1  (V19) gid is the published name of the key in use and that of the key whose share this helper has loaded, p is not i, ek is valid, and the application confirms that the owner of place p of this description asked for this repair under (gid, p, ek).
2  (key, ct) = ML-KEM.Encaps_internal(ek, Coins(seed, i, ek)[0..32])
3  y = i || ct || Wrap(key, i, ct, seed_U for U in common(i, p))
4  (V27) a second run of steps 2 and 3 gives y again, and then HK("mac", [seed, gid, i, seed_U for U in common(i, i), as one part]) is the kept mac, and a stored list of the held sets is common(i, i);   send y

Restore (new device, on at most N messages):
5  run Check on the recovery data;   abort unless gid is that of Request
6  for each message of the right length whose sender number is a party other than p: decapsulate and unwrap it, and keep each seed whose SeedId public lists for its U
7  abort unless every U in common(p, p) has a seed
8  secret = these seeds;   form mac and box as in step 20 of key generation, under the new seed;   open the box and run Load on the opened bytes;   keep p and box
```

Each step aborts unless the suite derives keys from seeds and $`1 \le p \le N`$. A new device serves one place: its seed is new, is not a seed of the description, and runs Request and Restore for a single $`p`$. No step checks this. From then on Recover takes $`p`$ and the box together with the new seed and the recovery data. No signature covers this box, so Recover checks the mac before Load. Restore opens no message until both checks of step 5 have passed, since Check alone names no group and the gid check does ([Table 1 on the order of tests](../proofs/order-of-tests.md#1-why-the-order-matters)). The old device's session count does not travel with the seeds, so each device counts under its own cap, and the caps of all devices of all parties, old ones included, sum to at most $`2^{64}`$ for a key ([section 9 of the proof](../proofs/rime.md#9-inputs-under-copies-and-at-the-host)). A repair changes neither the recovery data nor the public key, and revokes nothing: the old seed still opens its box.

A party is honest only if all its devices are. A new device counts among them as soon as it has shown ek, even if Restore never ran or failed, since its seed or dk opens each helper's message to it ([measured](../code/calc/security/attacks-rime-repair.py)). An owner that gives up a device with no box destroys its seed and dk. A cloned or repeated run deals the same seeds under other gids, so every device that has shown ek under any gid on the description must be protected like a share of the key in use, or destroyed together with its seed and box. No step checks this.

The security of a repair depends entirely on check (V19). Help itself compares gid with that of the loaded share alone, so the helper's host passes it the published gid and no other. A helper that confirms a wrong key hands out seeds, and one such message for an honest $`p`$ gives $`T - 1`$ corrupt parties the key. The confirmation must therefore come from the owner of $`p`$, over a channel that authenticates the owner and is not controlled by the coordinator, and the owner reads ek from its own new device. A confirmation serves only the description for which it was given, as an approval does ([section 10](rime.md#10-what-the-caller-must-ensure)). It names its kind, gid, $`p`$ and ek. It names pid too, which the host compares with the helper's process, or the host compares its gid with the signer that it recovered under the description of the confirmation. The owner of $`p`$ is the party from which the host took the key at place $`p`$ of this description, and the statement that came with this key also names a channel to the owner that does not rest on the seed. A record of published names is not enough: a second group on the same machine can publish the protected gid, its own owner of $`p`$ confirms its own ek, and the message gives $`T - 1`$ corrupt parties the key ([proof](../proofs/second-committees-rime-nunatak.md#11-games-premises-and-counts), [measured](../code/calc/security/second-committees-rime-repair.py)). The confirmation binds every byte of ek, since a search over keys can match a short code: a code of $`b`$ bits is matched after about $`2^b`$ keys ([measured](../code/calc/security/attacks-rime-repair.py) at 5, 7 and 9 bits: 27, 119 and 498 keys on average). A helper's message has $`1570 + 32\binom{N-2}{T-1}`$ bytes.

## 5. Estimates of the share

In suites 7 and 8 a signer subtracts a noisy *estimate* from its share, and the key check and the accept test read the remainder, the *residual*. Responses still use the whole share. Keys are derived from seeds (section 4), and flags come first.

A row has four or seven further integers:

- ve1 and ve2 are the variances of a pair's noise in the two parts of a scaled vector. Both are 0 if the row has no pair estimates.
- wout and win weigh a pair's estimate, in units of $`2^{-16}`$: wout when the other party is outside the signer set, win when it is inside.
- vo1, vo2 and wown, if present, are the variances and the weight of a party's own estimate.

$`K`$ is about twice the mean number of attempts per signature, so between about one session in eight and one in sixteen fails and is repeated. At 7 of 10 in suite 7, $`K`$ equals the mean, and more than a third of sessions fail.<sup>[measured](../code/calc/rime/variant_rates.py), [all rows](../code/calc/rime/_variant_rates.txt)</sup>

```text
suite 7:  T N vp1 vp2 K V hid lnMZ nom tilt off nb | ve1 ve2 wout win [vo1 vo2 wown]
3 5 47899 1990 10 150200000 21618 172340000000 456400000 34 -41025384416 9 | 213 144 133067 50051
4 5 25508 1075 20 121200000 22520 16848000000 47900000 34 -40745720020 7 | 0 0 0 0 213 143 53469
4 7 44065 1852 25 123700000 22741 679210000000 2078000000 32 -38770903018 10 | 440 296 163119 48241
5 7 48629 2033 66 104700000 23482 157310000000 504200000 32 -38805325196 9 | 329 222 91275 22856 593 399 76219
5 9 38449 1617 90 106800000 23705 17469000000000 59520000000 30 -36780326544 12 | 782 526 559622 122797
6 9 43013 1796 274 93100000 24334 652380000000 2312000000 30 -36579223665 10 | 461 306 158927 55407
7 10 40010 1685 480 83200000 24931 624740000000 2350000000 30 -36937000000 10 | 592 398 126882 31682 1372 923 82055

suite 8:  the columns of suite 7
4 7 860 350 8 99000000 20450 267300000000 454000000 26 -31970000000 9 | 9 62 160000 49000
5 7 760 465 12 84000000 21160 62550000000 116000000 26 -31740000000 8 | 5 28 137000 57000
5 8 860 350 12 84000000 21160 254400000000 473000000 26 -32180000000 9 | 9 62 160000 53000
6 8 760 465 20 73000000 21710 60880000000 123000000 26 -31970000000 8 | 5 28 136000 59000
5 9 730 327 12 85000000 21280 6736000000000 13000000000 26 -32430000000 11 | 16 107 559000 123000
6 9 860 350 20 73000000 21710 246000000000 495000000 26 -32420000000 9 | 9 62 158000 55000
7 10 860 350 40 68000000 22700 247000000000 520000000 26 -32670000000 9 | 9 62 157000 58000
```

Load computes the estimates once it has the keys.

```text
Estimate(key, v1, v2, sets) = Sample(key, ESTIMATE, H("estimate", [sid]), v1, v2) + Scale(sum of s_U over sets)
                              with ESTIMATE = 10; abort if the draw fails
g_l = Estimate(kappa_il, ve1, ve2, common(i, l)) for each l other than i, if ve1 > 0
g_i = Estimate(kappa_i, vo1, vo2, common(i, i)), if the row has an own estimate
Residual(i, S) = shat - ((sum over l of weight(l) g_l) >> 16)
                 with weight(l) = wown if l = i, win if l is in S, and wout otherwise

(V9)   KeyCheck passes on Residual(i, S), for each signer set S that holds i.
(V16)  flag_j = pick_j exists and Accept(c_j, Residual(i, S), ybar_j, coins)
```

Both ends of a pair compute the same estimate, and estimates are never sent. Each estimate has a single noise for the life of the key, since a second noise on the same sum would reveal more about the pieces. The bound nb applies to the residual only. A coefficient of the share is below $`2^{18}`$ in absolute value, and a coefficient of the weighted sum below $`2^{34}`$.

## 6. The open form

Suite 9, the open form, sends responses without masks, and the coordinator tests each one with the integers of the sender's rank. A signer also accounts for the attempts that it rejects: for each attempt it *responds*, *excuses* itself by opening a committed coin, or *abstains*. Commit holds $`K' = K + 4`$ attempts. Four of them are opened as *audits*, and the other $`K`$ are *live*. The form has no bound sessions. A repeat of Offer's fresh bytes reveals the share whatever the salt, since the coordinator audits some nonces, and an audit can open a seed that answered in another session ([measured](../code/calc/security/randomness-rime-audits.py)).

A copy of a party after Offer or after Commit reveals the share in the same way. A party never hedges the salt in this form, since the judge forms tk from its own salt and would convict it.<sup>both [measured](../code/calc/security/randomness-rime-audits.py)</sup> So the rule on saved machines of [section 10](rime.md#10-what-the-caller-must-ensure), which rests on the hedge, does not apply.

**Shares.** Each piece goes whole to the least of its holders in $`S`$. The *rank* of a signer is its position in $`S`$, counted from the least party. Signer $`i`$ has the share $`\mathbf{s}^{(i)} = \sum \mathbf{s}_U`$ and the public image $`\mathbf{t}^{(i)} = \sum \mathbf{t}_U`$, both over the sets $`U`$ whose least holder in $`S`$ is $`i`$. So $`L = 1`$ and $`Z = 64V`$. Shares of lower rank are longer, and each rank has its own V, lnMZ, nom and nb, with two more integers: a ceiling Qb on the squared shift, and the *forcing level* Phi, printed in units of $`2^{48}`$. At $`N = T`$ all ranks share one set of integers. Pieces are Gaussian, as in section 3.

```text
suite 9:  T N vp1 vp2 K hid tilt off | V lnMZ nom nb Qb Phi, for each rank
2 2 14689 557 9 20765 36 -40888982674 | 210000000 4547400000 8840000 6 14404000 45753
2 3 13998 552 11 21033 34 -40380000000 | 240400000 6992200000 17250000 6 28761000 39923
    | 190800000 4396800000 8623000 6 14399000 44418
2 4 13852 552 12 21194 34 -40410000000 | 258700000 8896600000 25770000 7 42965000 36232
    | 179300000 4264500000 8587000 6 14352000 43733
2 5 13994 571 14 21109 34 -40450000000 | 259000000 10459000000 35210000 7 58735000 32370
    | 175400000 4287400000 8801000 6 14720000 43036
3 3 14270 557 17 21702 36 -40901049006 | 151400000 3881300000 8737000 6 14275000 41850
3 4 14109 588 31 22214 34 -40650000000 | 185700000 7848300000 26970000 7 45207000 30279
    | 162200000 5985000000 17980000 6 30171000 33444 | 128800000 3766900000 8989000 6 15118000 38556
3 5 16377 599 52 22609 34 -40750000000 | 210900000 12396000000 57890000 7 97075000 21781
    | 167400000 7802900000 28950000 7 48630000 27375 | 116100000 3746100000 9648000 6 16268000 35922
4 4 14052 557 36 22467 36 -40897845931 | 120600000 3492900000 8683000 6 14220000 38548
4 5 16377 599 125 23254 34 -40650000000 | 155600000 8777300000 38600000 7 64796000 21917
    | 141300000 7241900000 28950000 7 48641000 24227 | 123500000 5526100000 19300000 7 32475000 27504
    | 98000000 3478700000 9648000 6 16283000 32963
5 5 14306 581 81 23108 36 -40619952429 | 101200000 3283000000 8972000 6 14674000 35302
```

**Commitments.** The coordinator compares a response with the sender's commitment, so hi is the plain top ten bits, $`\mathbf{w} \gg 13`$. Pads and sums have $`B`$ bits a value in place of ten, where $`B`$ is the bit length of $`1023T`$. The opened sum is $`2^{13} x + 2^{12} T \bmod q`$ for $`x`$ = (sum − sum of pads) mod $`2^B`$.

**Key generation.** There are no pair keys. Each party has a *session key* pair of ML-DSA-87 instead, and these steps change.

```text
step 11  root = Deal("root");   kappa_i || ks = H("root/key", [root]);   (svk_i, ssk_i) = ML-DSA-87.KeyGen_internal(ks)
step 14  entry = tag_l for l > i || KeyId(kappa_i, i, i) || svk_i || hidden
step 19  public lists KeyId(kappa_l, l, l) || svk_l for each party l
step 20  secret = root || seed_U for all held U
Load     (V8) also compares svk_i with public, and (V9) takes the integers of the rank of i in S
```

**Session.** The handle commits to the seeds of all nonces and coins before the coordinator draws its salt, and Commit names the signer set. The 32-byte string aud, which the coordinator draws once all commitments and the message are in, selects the audits. F takes two further purposes, SEED = 8 and BLUR = 9. A party serves a handle only on the channel on which it made the offer.

```text
Offer:
 1  label = H("offer", [gid, i, 48 fresh bytes])
 2  for j < K':  ns_j || cs_j = F(kappa_i, SEED, j, label)[0..96], 48 bytes each
                 dn_j || np_j = H("nonce-seed", [gid, i, j, ns_j], 64 + 96);   dc_j || cp_j = H("coin-seed", [gid, i, j, cs_j], 64 + 8)
 3  list = dn_0 || dc_0 || dn_1 || dc_1 || ...;   hd = H("handle", [list]);   send hd

Nonce(l, j, np, tk) = Sample(key, NONCE, label, 32 V, V), for key || label = np xor H("nonce", [tk, j], 96) and V of the rank of l
Coin(l, j, cp, ssid) = the 64-bit integer cp xor H("excuse", [ssid, l, j], 8)
Live(aud):  idx = 0, ..., K' - 1;  for m = 0 to 3: remove entry number (the 4-byte integer at offset 4m of aud, mod the length of idx);  return idx

Commit(hd, salt, S):
 4  (V12) on S;   tk = H("token", [gid, i, hd, salt, S])
 5  for j < K':  ybar_j = Nonce(i, j, np_j, tk);   hi_j = (image of ybar_j) >> 13;   abort if a draw fails
 6  dv = Sample(kappa_i, BLUR, tk, 2^32 - 16, 2^28);   g_j = 2^12 dv[j] + dv[1280 + j];   abort if the draw fails
 7  sd = F(kappa_i, TAG, 2, tk)[0..48];   cm || pad = H("commit", [gid, i, S, sd], 64 + 192 B K')
 8  sw = pack(hi + pad, B), with pad read as B-bit values;   send cm, sw, list and a new handle

Reveal(hd, aud, cm_l for l in S, sum, ctx, msg):        sum holds the K live parts
 9  (V12) to (V14);   ssid = H("session", [gid, mu, S, aud, the joined cm_l, sum])
10  sig = ML-DSA-87.Sign_internal(ssk_i, m, F(kappa_i, TAG, 3, tk)[0..32]), where m is gid || i || ssid
        under the context "rime/open-65/session", framed as in line 10 of Algorithm 2 of FIPS 204
11  send sd, ns_j for the four audited j in increasing order, and sig

Sign(hd, sd_l for l in S, sig_l for the other signers):
12  (V15), with S among the parts of the hash.   (V20) Each sig_l verifies under svk_l on gid || l || ssid.
13  pick_j = Steer(mu, opened sum of attempt j) for each live j;   abort if no attempt has a pick
14  for each live j: outcome_j = 0 if there is no pick; else
        outcome_j = Rule(c_j, shat, ybar_j, g_j, Coin(i, j, cp_j, ssid), the 64-bit integer F(kappa_i, COIN, j, tk)[0..8])
        z_j = y_j + c_j shat_1, over the integers;   if outcome_j = 1 and Short(z_j) fails: outcome_j = 3
15  (V21) Spread holds on the responses.
16  send pack(outcomes, 2), then for each live j: pack(2^19 - z_j, 20) if 1, cs_j if 2, nothing if 0 or 3
```

Of $`\mathit{ns}_j`$, $`\mathit{cs}_j`$ and $`\mathbf{z}_j`$, at most one ever leaves for an attempt. Rule returns 1 (respond), 2 (excuse) or 3 (abstain). It computes both branches, and only its result may show. Short and Spread run in constant time too, since they read responses that may stay secret, and so does Nonce. Nonce seeds and nonces of live attempts (with np, key and label), coin seeds with no excuse (with cp and the coin), blurs, private coins and responses that are not sent stay secret for ever: a nonce seed beside its response reveals the share at once, and a coin beside its response reveals it over many sessions ([limits](../proofs/rime-variants.md#7-the-open-form-names)).

```text
Rule(c, shat, ybar, g, u, u'):        Phi is here the printed value times 2^48
1  W = c shat;   Q = |W1|^2 + 2 |W2|^2;   e = 2 (<y, W1> + 8 <y', W2>) + Q + lnMZ
2  r = isqrt(2^65 max(Qb - Q, 0) Z);   floor = 2^32 Phi
3  a = Exp(2^32 e);   a' = Exp(2^32 (e + Qb - Q) + (r g >> 28) + 1)
4  if u < Phi:  return 1 if Phi (u' + 1) <= 2^32 a', else 3
5  gap = a - min(floor, a') if a >= floor, else max(a' - floor, 0)
6  return 1 if (2^64 - Phi) (u' + 1) <= 2^32 gap, else 2

Exp(x):  clamp x to [0, 2^80 - 1];  a = 2^96;  for each set bit m of x, from the lowest: a = a P'[m] >> 96;  return a
         No value of Rule, Exp or P' may wrap: both sides in lines 4 and 6 reach about 2^128, and the product in Exp 2^192.
P'[m]:   as P[m] of the accept test, with 2^32 Z for Z, m = 0 to 79, and p >> 160

res_j = A z_j - c_j t^(l) - (2^13 hi_j + 2^12), centred mod q, for the signer l of z_j
Short(z_j):  every |z_j| <= isqrt(1058 V) and every |res_j| <= isqrt(529 V // 16) + 2^12
Spread:      for na responses, a1 = sum of c_j* z_j and a2 = sum of c_j* res_j, over the integers:
             |a1|^2 <= 75264 na 32 V  and  |a2|^2 <= 90317 na (V + 5592406)
```

**The judge.** The coordinator tests each message of signer $`l`$ with the integers of its rank. A message that fails *convicts* $`l`$, and so does a wrong length or encoding at any step. If several messages of a step fail, only the least sender is convicted. An empty value is silence, which is never judged.

| Step | Test |
|-|-|
| Commit | H("handle", [list]) is hd. |
| Reveal | sd gives cm. Each value of sw less pad is below 1,024. sig verifies. Each audited seed gives its digest, and its nonce does not fail and gives that part of hi. |
| Sign | Outcomes are 0 exactly where there is no pick. Each response is Short. Each opened cs gives its digest and a coin of at least the printed Phi times $`2^{48}`$. Spread holds. |

The coordinator combines the attempts to which all signers responded. If a session ends with no signature and no conviction, it *suspects* the signers that were silent or aborted, and if there are none, those with the most abstentions, provided that some signer abstained. A host runs one coordinator for a key. It keeps the parties in a list, whose order outlasts a restart, asks the first $`T`$, holds one batch of commitments open at a time, discards none before its last judgement, a name or its timer ends it, and moves a convicted or suspected party to the end of the list. It also suspects a signer that gives no handle, or whose channel closes between a round of Offer requests and the Commit requests, also if the handle of this signer waited or has come. [The rates on names](../proofs/rime-names.md) assume these rules. They leave out one case in which an honest party becomes a suspect: a second coordinator that an honest party serves can spend its approval first, or fill a bound on states that coordinators share. Repeated at more than $`N - T`$ parties, this can stop a message with no cheater named.<sup>[measured](../code/calc/security/attacks-rime-names.py) at 2 of 3</sup> A conviction needs channels that authenticate each message and bind each reply to its request, and it convinces this coordinator alone.

**Frames.** No request after Offer names gid, and no reply names its request. So a reply of party $`l`$ travels behind HK("reply", [gid, le($`l`$, 2), le(step, 2), request]), where step is 1 for Offer, 2 for Commit, 3 for Reveal, 4 for Sign and 6 for the request of section 7 (the clear form also takes 5, 7 and 8, for Respond, Attest and Accuse). The party forms this value once, on the step that it ran and the bytes that the step took, and stores it with the reply. The request of Offer is a fresh name of 32 bytes that the coordinator draws and only the frame reads. In the clear form the mode follows in one byte, the frame reads all 33 bytes, and the step takes the mode alone. A refusal travels as no reply or as an empty one. The coordinator forms the value on the request that it sent in this session, drops a reply under another value, and waits on until its timer ends. Then it counts the signer as silent. It sends a handle once, so after a failure at Commit all signers make a new Offer, unless a handle of the other mode of the clear form waits. It drops the handles of a party that it names or whose channel has closed. With no frame, a handle of another key or a stored reply to another request convicts an honest party. Anyone can compute a frame, so the sender of a reply comes from its authenticated link, which carries the replies of one signer alone: a party that relays the bytes of others, as in key generation, could otherwise be convicted on them.<sup>both [measured](../code/calc/security/attacks-rime-names.py)</sup>

## 7. Two signers save a round

This schedule serves the masked, flags, open, clear and shaped forms, and not the forms with one round. [Proposition V8](../proofs/rime-variants.md#8-two-signers-save-a-round) carries each bound on forgery over to it. Here $`T = 2`$, and the coordinator runs on the machine of one signer, the *local* signer. For the local signer to count as honest when the coordinator is corrupt, its memory, storage, source of randomness and approvals must be closed to the coordinator, for both reading and writing. The signer's steps are unchanged, but the remote signer also needs code that runs its Reveal and Sign back to back (steps 2 and 3 below). Commit runs before the message, as in the main specification.

1. The coordinator gives Reveal to the local signer, takes its reply and runs the tests of the form on it. With bound sessions the seed is gated, so only its length can be tested here.
2. It then sends the remote signer one message: the Reveal request, followed by the local signer's sd and, in the open form, its sig, or in [the clear form](rime-clear.md), its tag. With bound sessions the appended value is the local signer's whole Reveal reply, and the remote signer removes the gates from both seeds: its own gate from the local signer's seed, and the listed gate from its own. So a false gate fails (V15).
3. The remote signer cuts these values from the end of the message and runs Reveal. It then forms the Sign request from its own Reveal reply and the values received, runs Sign, and sends both replies in one message.
4. The coordinator splits the reply at the length of a Reveal reply and runs the tests of Reveal on the first part. It judges the local signer's value of step 1, the one that it sent in step 2, and in the clear form it refuses another, which would convict an honest remote signer ([measured](../code/calc/security/attacks-rime-names.py)). In the forms with a judge an empty part is silence, at step 1 too. It then sends the local signer its Sign request, as usual, runs the tests of Sign on the local reply and the second part together, and combines. If the session ends before this request, as at a dispute on pair seeds, the second part is not tested.

The message of step 2, the *joint request*, is a step of its own, which the transport names. The remote signer keeps these rules.

- It takes $`T = 2`$ from the description, and refuses a request that is shorter than the appended values.
- It takes the state that Commit left and uses it up in one act (V11), so that no Reveal and no second joint request finds it. A state that answers twice gives a corrupt local signer the key. Under the rule on saved machines of [section 10](rime.md#10-what-the-caller-must-ensure), the joint request takes the place of Reveal: the host takes it whole, then the state, then reads the value from outside the process, and refuses unless it is the kept one.
- (V14) reads ctx and msg of the request as cut, the bytes that $`\mu`$ hashes. An approval tested on other bytes lets a signature through that nobody approved.
- Once (V11) to (V14) have passed, and before Sign runs, the host marks the use of the approval and tests and raises its count of sessions, in a store that no restart or restore lowers, as in [Table C](../proofs/rime.md#9-inputs-under-copies-and-at-the-host). Both stay if Sign aborts. With mark and count after Sign, tries that Sign refuses pass more Reveals than the approval or the cap allows.
- (V15) tests the local signer's seed, and before any test of a nonce (V18) tests its tag, with bound sessions and in the clear form, and (V20) its sig in the open form. Without (V15), a copy of the remote state gives a corrupt local signer the key. Without the tag, copies of the remote state let one nonce be tested on two challenges.

Each of these losses, and the loss of the key to a corrupt remote signer when the coordinator can read the local memory, was [measured](../code/calc/variants/rime_pair_fault_inputs.py) in suite 15 at 2 of 3.

If the remote Reveal aborts, the remote Sign does not run, and if either step aborts, the state ends and nothing is sent. The host stores the joint reply alone, once both steps have passed. In the clear form the remote signer keeps the record of a Reveal that passed, even if Sign aborts. In the flags forms Respond follows as a second round, and in mode 1 of the clear form it follows at most twice.

## 8. One round after the message

Suite 10, the stamped form, signs in one round once the message is known. Two rounds, Commit and Bind, run ahead of the message for a named signer set, and commitments travel in the clear. A commitment holds $`K`$ nonces and $`m`$ further short vectors, the *columns*. The message selects small *digits*, which mix the columns into each nonce, as the binding factor does in FROST. A *stamp* of 66 bytes names the batch of commitments and stands at the head of the context string. Key generation, shares, masks, Accept and Combine are those of suite 6.

**Parameters.** The column lam, in the place of tilt, holds the bound on the digits, and off holds the bound of the key check. A second group gives the filter bound, the variances vx1, vx2 of a nonce's *free part*, the variances vc1, vc2 of a column, and a list of odd bases. There are $`m = 8 \times`$ (number of bases) columns. Column $`a`$ takes base number $`a`$ modulo the number of bases, counted from 0, and b_a names it.

```text
suite 10:  T N vp1 vp2 K V hid lnMZ nom lam off nb | filter vx1 vx2 vc1 vc2 bases
2 2 261 112 8 93600000 19070 1570000000 1820000 83600 1583000 4 | 2800 2660000000 49500000 55500 1020 7 7 9
2 3 261 112 9 93200000 19180 7114000000 9097000 87500 1641000 6 | 2800 2750000000 51400000 56000 1040 7 7 9
2 4 277 112 9 102000000 18960 8019000000 10950000 87300 1655000 6 | 2800 2510000000 43400000 51000 871 7 7 9
2 5 295 112 10 101000000 19180 8702000000 12840000 91100 1656000 6 | 2800 2620000000 47000000 52200 923 7 7 9
3 3 261 112 13 73800000 18870 1389000000 1820000 46600 1583000 4 | 2800 1600000000 23500000 59700 882 5 5 5 5
3 4 311 112 17 77300000 19190 7094000000 11050000 51600 1645000 6 | 2800 1630000000 24300000 57500 863 5 5 5 5
3 5 295 112 22 79700000 19530 77440000000 139400000 57700 1666000 8 | 2800 1680000000 26100000 55900 876 5 5 5 5
4 4 261 112 25 60100000 20120 1253000000 1820000 49100 1583000 4 | 2800 1350000000 22700000 56400 953 3 3 3 5 5
4 5 295 112 33 73400000 19780 7526000000 12840000 28500 1662000 6 | 2800 924000000 11700000 62400 787 3 3 3 3 3 3
```

**Key check and steering.** The key check bounds the worst challenge alone. After line 4 of KeyCheck, put room = $`2^{10}`$ off − mean, and return whether room is positive and (4 filter · sum of un[j]^2 over j ≥ 1) >> 20 is below room^2. Steer moves no coefficient: it runs choice 0 alone, with the row's filter bound.

**Session.** Offer is that of the main specification.

```text
Vec(index, v1, v2) = Sample(kappa_i, NONCE, H("nonce", [tk, le(index, 2)]), v1, v2);  abort if it fails

Commit(hd, salt, S):
 1  (V12) on S;   tk = H("token", [gid, i, hd, salt, S])
 2  for j < K:  ybar_j = Vec(j, 32 V, V);   xbar_j = Vec(4096 + j, vx1, vx2);   hi_j = (image of ybar_j + xbar_j) >> 13
 3  for a < m:  pbar_a = Vec(8193 + a, vc1, vc2);   col_a = (image of pbar_a) >> 5
 4  sd = F(kappa_i, TAG, 3, tk)[0..48];   cm || pad = H("commit", [gid, i, sd], 128)
 5  send cm, pack(hi, 10) || pack(col, 18), and a new handle

Bind(hd, cm_l for l in S, total):      total = pack(sum of hi mod 1023, 10) || pack(sum of col mod 261888, 18)
 6  (V13);   keep the list and total;   send sd

Sign(hd, sd_l for l in S, ctr, length of ctx, ctx, msg):      ctr has 2 bytes
 7  (V15), with pads of 64 bytes;   dg = H("batch", [gid, S, (the joined cm_l) || total, the joined pad_l])
 8  (mu, ssid, d_0, ..., d_(K-1)) = Content(dg, ctr, ctx, msg);   (V22) ctx has at most 189 bytes, and the content passes.   (V14)
 9  if F(kappa_i, TAG, 2, tk)[0..2] mod 4096 = 0:  send K flags of 0 and stop
10  picks = Picks(dg, mu, total, digits)
11  steps 13 to 17 of the main Sign, where Accept reads ybar_j, and the response takes
        ybar_j + xbar_j + sum over a of d_(j,a) pbar_a   in place of ybar_j

Stream(f, j, size) = H("content", [dg, mu || le(f, 1) || le(j, 2)], size)
Content:   stamp = dg || le(ctr, 2);   mu as in FIPS 204, for the context stamp || ctx;   ssid = Stream(0, 0, 64)
           d_j = Digits(j);   it passes if the first byte of ssid is 0 and Narrow(d_0, ..., d_(K-1)) holds
Digits(j): top = the least 256 // b * b over the bases;   keep the bytes below top in Stream(1, j, 280 m), pad with zeros;
           polynomial a takes the next 256 kept bytes v, each as v mod b_a - b_a // 2
Fresh(j):  s = Stream(2, j, 816);   o = 1,792 zeros;   read 2-byte integers mod 2048 from byte 10 on
           for e = 0 to 79:  read x until x <= 1712 + e (or take x = 1712 + e if none is left);
                             o[1712 + e] = o[x];   o[x] = 1 - 2 (bit e of s[0..10])
Picks:     D_a = (2^5 (column part a of total) + 15 T) mod q;   v_j = (2^13 (part j of total) + 4095 T) mod q
           pick_j = Steer(mu, A Fresh(j) + v_j + sum over a of d_(j,a) D_a);   its offset is u_j + Fresh(j)
```

The form has no bound sessions, and no bound under copies is claimed for it, also under the rule on saved machines of [section 10](rime.md#10-what-the-caller-must-ensure). A state answers one Sign. At the median, at most four to six answers on one token give the share, and beside $`T - 1`$ corrupt signers $`2^{17.1}`$ to $`2^{21.2}`$ tokens that are used twice give it too.<sup>[computed](../code/calc/security/randomness-rime-once-counts.py)</sup> A refusal shows neither its reason nor its time, since [the theorem on the order of tests](../proofs/order-of-tests.md#2-the-rule-and-the-theorem) covers suites 1 to 8, 11 and 12 alone. The test against passing faults is not defined for this form ([Table D](../proofs/rime.md#9-inputs-under-copies-and-at-the-host)). Nonces, free parts and columns are erased with the state and stay secret for ever. Once the first parts of a signer's columns are read, also after the session, the digits bind nothing: beside $`T - 1`$ corrupt signers, a search on challenges forges in about $`2^{134}`$ steps with one token and $`2^{114}`$ with three.<sup>[computed](../code/calc/security/randomness-rime-columns.py), and measured on a reduced set of challenges</sup> The seed sd and its pad are secret until Bind. The coin of line 9 is read after all checks and the approval, and a signer must obey it. The duties of the main specification that approve a Reveal or count the sessions that a party binds, those of [Table C](../proofs/rime.md#9-inputs-under-copies-and-at-the-host) among them, apply to this Sign and not to Bind. Once line 8 has passed, and before the reply is stored or leaves, the host marks the use of the approval and tests and raises its count of sessions, in a store that no restart or restore lowers. The coordinator tests each sd at Bind. Once it has the message, it counts ctr up from 0 until the content passes, which takes about 500 trials ([measured](../code/calc/security/randomness-rime-digits.py)). If no 2-byte value passes, it may keep the batch for another message, since no signer was asked.

Narrow bounds the largest singular value of the $`K \times m`$ matrix of digits at each root of $`X^{256} + 1`$, by a Cholesky elimination in integers below $`2^{62}`$ in size. CS[e] is $`2^{14} \cos(\pi e / 256)`$, rounded to the nearest integer, and complex numbers are pairs of integers.

```text
Narrow(d):  for s = 0 to 127:
1   v[j][a] = (sum over p of d_(j,a)[p] CS[p (2s + 1) mod 512], sum over p of d_(j,a)[p] CS[(p (2s + 1) + 384) mod 512])
2   G[i][l] = (2^28 lam [i = l] - sum over a of v[i][a] conj(v[l][a])) >> 17, on each part, for i <= l < K
3   for p = 0 to K - 1:
4       fail if Re G[p][p] <= 0, or if for some i > p:  Re G[i][i] <= 0, a part of G[p][i] exceeds 2^11 lam in size,
            or |G[p][i]|^2 > Re G[p][p] Re G[i][i]
5       for i > p:  h = 2^30 conj(G[p][i]) // Re G[p][p];   for l >= i:  G[i][l] = G[i][l] - (h G[p][l] >> 30)
```

**Verification.** The output is the stamp followed by the ML-DSA-87 signature, 4,693 bytes in all. A verifier refuses an output of any other length and a ctx of more than 189 bytes, and takes the first 66 bytes as the stamp. It supplies ctx itself, and runs ML-DSA.Verify on the last 4,627 bytes with the context stamp || ctx. These bytes are also a plain signature under that longer context, so the key must serve no use that gives contexts of 66 bytes or more another meaning. A verifier applies this rule to keys of suite 10 alone, since under another key a signature on a context of 66 bytes or more passes as a stamp and a shorter context.

[The plain form](rime-one-round-plain.md) drops Bind and the stamp, and signs under any context.

## 9. Sizes

Table 3 gives the bytes of each message, without ctx and msg. Replies of the open form are counted with their frames, and a first Offer there takes a request of 32 bytes and a reply of 128. A padded attempt has $`b_p`$ = 1,920 bytes at ML-DSA-65, 2,560 at ML-DSA-87 and $`192B`$ in the open form. A masked response has $`b_r`$ = 3,680 or 5,152 bytes.

**Table 3.** Messages of a session, as request; reply.

| Form | Commit | Reveal or Bind | Sign | Respond |
|-|-|-|-|-|
| masked | 96; $`128 + b_p K`$ | $`67 + 64T + b_p K`$; 48 | $`64 + 48T`$; $`\lceil K/8 \rceil`$, and $`b_r`$ for each flag | |
| flags | as masked | as masked | $`64 + 48T`$; $`\lceil K/8 \rceil`$ | $`64 + \lceil K/8 \rceil`$; at most $`4 b_r`$ |
| open | 98; $`192 + (b_p + 128) K'`$ | $`97 + 64T + b_p K`$; 4,931 | $`64 + 48T + 4627(T-1)`$; $`64 + \lceil K/4 \rceil`$, 3,200 a response, 48 an excuse | |
| stamped | 98; $`128 + 2560K + 4608m`$ | $`64 + 64T + 2560K + 4608m`$; 48 | $`67 + 48T`$; $`\lceil K/8 \rceil`$, and $`b_r`$ for each flag | |

The [Python reference](../code/rime/reference) writes the [vectors](../code/rime/vectors), and the [Rust crate](../code/rime) replays the transcripts of the forms that it builds.
