# The transcription of Algorithms 6 to 8

[Note 000014](../../000014-standards/README.md) defines FIPS 204 and FIPS 202 clause by clause, with unbounded loops. Algorithms 6 to 8 and the samplers are written here in the form the games need, as programs that query oracles and stop at bounds, with the norm tests of signing, the cut of ρ, K and tr from sk and the index bytes of Algorithms 32 and 34. The rest is taken from note 000014 through short adapters for lists of numbers ([OnLists](shared/OnLists/)). This transcription underlies the verifier in the [forgery game](../README.md#the-game) and the claims about what the code computes. It departs from the text at four points.

1. **Bounded loops.** When a bound is reached the result is `none`. The code then replies with the empty string or rejects, and the game counts `none` from the verifier as acceptance of the forgery. Every bound is above the minimum of Appendix C, also with the 821 attempts in NIST's list [FIPS 204: Potential Updates (Errata)](https://csrc.nist.gov/pubs/fips/204/final).

   | Loop | Bound | Appendix C | log₂ of the chance to reach it (44, 65, 87) |
   |---|---|---|---|
   | RejNTTPoly | 1,008 bytes | 894 | −546 |
   | RejBoundedPoly | 512 bytes | 481 | −2,275, −304, −2,275 |
   | SampleInBall | 256 bytes (87: 384) | 221 | −531, −425, −600 |
   | Sign_internal | 1,024 attempts | 814 (update: 821) | −384, −319, −436 |

   These chances are computed ([streams.py](../code/tools/streams.py)) for one call on uniform bytes, and for independent attempts with the expected numbers of repetitions in that list, 4.36, 5.14 and 3.91. The claim `complete` proves a weaker bound over random oracles.
2. **The empty M′ at ML-DSA-87** is refused by `sign` (result `none`) and `verify` (rejection), because tr ‖ M′ then has 64 bytes, the length of c̃. Algorithms 2 to 5 never form it.
3. **Bytes.** M′ is a byte string, where the text uses bits. The adapters take entries modulo 256, pad short strings with zeros and reduce values into the range of an algorithm.
4. **Omissions.** Algorithms 1 to 5, verification on a given μ and Algorithm 49 are not used.

Written here:

| Algorithm | Definition | File | Remark |
|---|---|---|---|
| 6 | `keyGen` | Fips/Sign | |
| 7 | `sign`, `signMu`, `passes`, `pass` | Fips/Sign | cuts ρ, K and tr from sk; the tests of lines 23 and 28 in one condition |
| 8 | `verify`, `w1Approx` | OnLists/Dsa, Fips/Verify | with the length tests of 3.6.2 |
| 29 | `sampleInBall`, `sibLoop`, `sibStep` | OnLists/Dsa, Fips/Expand | one loop over the bytes |
| 30, 32 | `coeffs`, `rejNTTPoly`, `expandA` | OnLists/Dsa | the first 256 accepted values |
| 31, 33 | `halves`, `expandS` | Fips/Parts, Fips/Sign | the same |
| 34 | `expandMask` | Fips/Sign | the index bytes written in place; κ + r stays below 2¹⁶ |

Taken from note 000014:

| Algorithm | Adapter | File | Remark |
|---|---|---|---|
| 11 | `counter` | Fips/Parts | |
| 14, 15 | in `coeffs` and `halves` | | |
| 16, 18 | in the encodings | | one reduction reads w₁ by `unpack` (OnLists/Base), on 10 and 13 |
| 17, 19 | `bitPack`, `bitUnpack`, `mask` | Fips/Parts | the bit length in place of the lower bound |
| 20 to 23, 26 to 28 | `pkEncode`, `sigEncode`, `sigC`, `sigZ`, `sigH`, `w1Encode` | OnLists/Dsa | `sigEncode` is empty for more than ω hints, which `weight` (Fips/Encode) counts |
| 24, 25 | `skEncode`, `secrets` | Fips/Parts | `skEncode` is empty if a value is out of range |
| 35 to 40, mod±, ‖·‖∞ | `power2Round`, `highBits`, `lowBits`, `makeHint`, `useHint`, `centred`, `norm` | OnLists/Dsa, Fips/Parts | |
| 41 to 48 | `ntt`, `times`, `scale` | Fips/Parts | |
| FIPS 202 | `keccakOracle`; `onBytes`, `over`, `pad` | Fips/Keccak, Keccak/Bytes | SHAKE in blocks of 64 bytes; Keccak-f, the sponge over a permutation and its padding, on bytes |

Fips/Sign, Fips/Verify and Fips/Expand exist once per parameter set, with the constants of Tables 1 and 2 written out in the first. Fips/Set names the set. Fips/Poly, Use, Keys and Ball read keys, matrices and challenges as polynomials, for the specification and the problems.

The specification [Signer/Spec](65/Signer/Spec.lean) restates key generation and signing on polynomials, along with their reveals (the values they declassify). The claims `refines` and `replies` state that the program's replies agree with both texts whenever ξ, sk and rnd have the right lengths. `signMu` leaves the length of μ untested, while the specification and the program return the empty reply unless μ is 64 bytes long. The claim `views`, one of the pins that test the definitions ([Pins.lean](common/Pins.lean)), gives the reveals in terms of the definitions above, except for the check at which a rejected attempt halts in the quick form of signing (the form that aborts early). `leakyShows` and `leakyCovers` determine that check.

## Other transcriptions

Note 000014 is the reference. Two theorems in [bridge/](bridge/Statement.lean) link `keyGen`, `sign`, `signMu` and `verify`, run with `keccakOracle`, to KeyGen_internal, Sign_internal, signing on μ and Verify_internal in [note 000014](../../000014-standards/lean/Standards/Fips204.lean).

- `Refines`: whenever one of the four returns a result, on ξ, sk, μ and rnd of the standard's lengths, the algorithm of note 000014 returns the same result. For `verify` this includes the length tests of Section 3.6.2; at ML-DSA-87 it rejects the empty M′.
- `Bounded`: on such inputs each of the four yields a value. It is `none` precisely when the loops of note 000014 need more bytes or attempts than listed in the table above, or when `sign` receives the empty M′ at ML-DSA-87. For `verify` this holds on inputs of the right lengths that are not refused and whose hints are well formed, and `verify` rejects the rest.

Hence an error in these definitions that shows under SHAKE on such inputs, for instance a norm test that is too strict, would also have to occur in note 000014. The bounds on streams are defined in the statement itself, for A and s as counts of accepted values. No claim relates the two texts under the oracles of the games; for the verifier alone, the lemma `Real.verify` (OnLists/VerifyEq) holds for any functions in place of SHAKE. The statements name nothing of note 000003; the proofs pass through forms of the algorithms in that note.

Where proofs compute with a definition of note 000014, they use a second form on arrays, lanes or numbers that is proved equal to it. These forms appear in no statement. Note 000001 imports the adapters, the samplers and the verifier for its [games on machine code](../../000001-threshold-ml-dsa/proofs/machine-code.md).

## Lattice problems

`advMLWE` ([Problems/Defs](65/Problems/Defs.lean)) and `succMSIS` ([Signer/Stmt](65/Signer/Stmt.lean)) follow [Kiltz, Lyubashevsky and Schaffner](https://eprint.iacr.org/2017/916), §§4.1.1 and 4.5.1. `advMLWE` is defined without an absolute value, which makes the bounds stronger. `succSTM` is SelfTargetMSIS instantiated with ML-DSA's hash chain, namely H applied to μ ‖ w1Encode(w₁) and then a bounded SampleInBall whose stream comes from a second random function. [Target/Std](65/Target/Std.lean) gives that paper's formulation, in which a single random oracle maps onto the challenges. The norm bounds ζ for SelfTargetMSIS and ζ′ for MSIS are formulas (22) and (23) of that paper at ML-DSA's parameters, and our bound for MSIS is ζ* = max(ζ′, ζ + γ₂) ([terms.py](../code/tools/terms.py)). The problems are restated over the integers by the pins `learning`, `shortVector`, `selfTarget` and `standardForm`, the last for solvers with one query.

| | 44 | 65 | 87 |
|---|---|---|---|
| ζ | 350,209 | 724,481 | 769,537 |
| ζ′ | 380,930 | 1,048,184 | 1,048,336 |
| ζ* (in `succMSIS`) | 445,441 | 1,048,184 | 1,048,336 |

## Test vectors

The script [tools/vectors.sh](tools/vectors.sh) compiles the definitions and runs vector files in the format of note 000003. `./check.sh full` runs the files stored in that note and, with `NIST=DIR`, the complete sets of NIST and Wycheproof, read from a folder arranged as [described there](../../000003-fast-mlkem-mldsa/vectors/README.md) ([record](../results/check-full.txt)).

- *ACVP.* All 615 ML-DSA cases pass: 75 for key generation, 360 for signing and 180 for verification, on both M′ and μ.
- *CAVP.* The 4,042 byte-oriented cases for SHA-3 and SHAKE pass, Monte Carlo tests excluded. Ten more SHAKE inputs, with lengths near a multiple of the rate, are compared with Python's hashlib in every run.
- *Wycheproof.* Of the 1,138 ML-DSA cases, 1,096 pass. The other 42 expect refusals that are not part of Algorithms 6 to 8: of a context longer than 255 bytes, or, in signing, of a key or seed of the wrong length or of a key whose s is out of range. The [code tests](../code/tests/README.md) set aside only 36, since the binaries refuse a key of the wrong length.
- *Note 000003.* Its rare and edge cases pass, save for six keys with s out of range.

None of these cases reaches a loop bound, and some boundaries are seldom reached, including the exact bounds on z and r₀ and the corner case of Decompose. For these, 412, 342 and 342 calls of the stage `oracles` in the [code tests](../code/tests/README.md) also run through the transcription. They override some of SHAKE's answers so that every test and every bound on a stream is reached and narrowly missed, and the results agree exactly with the Python implementation's. The two theorems above cover the bound of 1,024 attempts.

The SHAKE vectors run on `keccakOracle`, compiled through forms proved equal to the definitions of note 000014; the SHA-3 vectors run on a sponge on lanes proved equal to its sponge. ML-DSA runs on an evaluator that absorbs once per 64 bytes of output; `Vectors.keccak_gives` proves that it yields the values under `keccakOracle`, and `run_gives` covers replaced answers. For the external interface the tool builds M′ itself, and to verify on μ it answers the query tr ‖ M′ with μ. The only change the script makes to the C that Lean generates is that constants are evaluated at first use rather than at load time.
