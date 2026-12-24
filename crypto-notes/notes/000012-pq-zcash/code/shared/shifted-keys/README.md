# Lattice signatures under shifted keys

This crate holds the four signers that let a wallet sign and prove in either order, with their verifiers and the witnesses that provers need.

| Scheme | Page | A row, bytes |
|-|-|-|
| 1, the one-message key | [A device that shifts its own key](../../../notes/signing/device-shift-signer.md), at its main set of tests C87N, with the messages of [either-order signing](../../../notes/keys/either-order-signing.md) | 7,232 |
| 2, the same key under a debt | [Deferred authorization](../../../notes/keys/deferred-authorization-debts.md) | 7,264 |
| 3, the twice-shifted key | [Either order under recursion](../../../notes/keys/either-order-under-recursion.md) | 14,496 for two |
| 4, the many-message key | [Rerandomizable lattice signatures](../../../notes/keys/rerandomisable-lattice-signatures.md) | 7,992 |

`sh run.sh` runs the tests and writes two files. `means.out` has the mean numbers of tries and trials over 50,000 rows of each scheme, the lanes' check on the matrix, the pass rate of the many-message signer's exact test and the effect of one fault on it. `times.out` has times on one core. The code uses AVX-512 where the compiler targets it, and does not run in constant time.

| File | What it holds |
|-|-|
| `signer.rs`, `wire.rs` | Schemes 1 to 3, and their requests, replies and rows |
| `many.rs` | Scheme 4. Its tables are read from the reference signer's header, and its trials follow [`signer.c`](../../keys/rerandomisable-lattice-signatures/signer.c) |
| `ring.rs`, `keccak.rs`, `words.rs` | The ring and the routines of FIPS 204, SHAKE and cSHAKE, and the ledger's tagged hash |
| `model.rs` | Accounts, groups and the link relation under the names of Lean's `DeviceSpec`, a toy ledger, devices and ideal proofs behind the trait `Proofs`, for the host tests of the three pages |
| `ffi.rs`, `include/shifted_keys.h` | A C interface to the static library |
| `bin/` | `vectors N`, `witness`, `matrix` and `verify` print test vectors and witnesses, and check replies from another implementation |

The tests compare key generation with an unmodified ML-DSA-87. For the verifiers' checks and the links' conditions they build a row or witness that fails one check alone, and that passes once the check is removed. The one exception is the range of the remainder in scheme 4, which has no such case. `tests/hostile.rs` puts a sum that wraps and a note spent twice to the toy ledger.

## Format

Integers are little-endian, and ‖ joins byte strings of fixed length. A *word* has 32 bytes. Rows are numbered from 0, as in Lean.

**Hashes.** SHAKE256 does the jobs that it has in FIPS 204. F(tag; x) is cSHAKE256 of x with the empty function name and the customization string "shifted-keys/" ‖ tag. H_t(words) is the ledger's hash, BLAKE3 of the block "pq-hash\0" ‖ 0 (8) ‖ t (8) ‖ net (8) ‖ chain (32) and the words (Lean's hashT).

**Encodings.** pack_b lists b-bit numbers, lowest bit first, polynomial by polynomial, as FIPS 204 does. planes_b of eight polynomials has 256 b bytes: bit k of byte 256 p + i is bit p of coefficient i of polynomial k (Lean's e1 and encP).

### Schemes 1 to 3

Scheme 1 is the one-message key of the tower, 2 the one-message key under a debt, and 3 the twice-shifted key.

| | Schemes 1 and 2 | Scheme 3 |
|-|-|-|
| Masks in (−g, g], margin β | g = 2^18, β = 120 | g = 3·2^17, β = 240 |
| r | [−4096, 4095] | [−4094, 4093] |
| e | [−4095, 4096] | [−4094, 4093] |
| Z, U, ω | 507783, 392960, 120 | 523657, 392960, 120 |

**Parameters.** ρ* = SHAKE256("shifted-keys/matrix 87", 32), A = ExpandA(ρ*) with 8 rows and 7 columns. pid = F(pid; scheme (1) ‖ ρ* ‖ g ‖ β ‖ −r_min ‖ r_max ‖ −e_min ‖ e_max ‖ Z ‖ U ‖ ω (4 each) ‖ net (8) ‖ chain (32)), one word.

**Keys.** account seed = F(account; device seed (32) ‖ label (32)), signer seed = F(signer; account seed), uw = F(upgrade; account seed), one word each. ρ′ ‖ K0 ‖ κ0 = F(key; signer seed ‖ pid), 64 bytes each. s = ExpandS(ρ′), reading two blocks for each polynomial (more only if 544 nibbles fall short). t = A s1 + s2 in [0, q). The export is pack_23(t) ‖ κ0, 5,952 bytes. h = ⌊(t + 1023)/2^11⌋ and t_lo = t − 2^11 h. The salt of the key word has two words: F(salt; κ0 ‖ pack_11(t_lo + 1023)), or in scheme 2 F(debt-salt; κ0 ‖ pack_23(t)). The key word is lk = H_196(salt, planes_12(h)), on 98 words.

**Draws.** Each scheme hashes its draw to 64 bytes sr.

- Scheme 1: sr = F(sr1; θ (64) ‖ pid ‖ κ0 ‖ build ‖ φ ‖ n (1)).
- Scheme 2: sr = F(sr2; κ0 ‖ θ (64) ‖ build ‖ m). For try a, ξ = F(xi; sr ‖ a), τ = H_1053(ξ, m), φ = f = H_1057(τ, ι), n = 0, and the debt is H_1051(f, kd). The message is m = H_20(ι, ⟨lo, hi⟩), the last word holding lo and hi in its first two 8-byte limbs.
- Scheme 3: the draw is θ (64), ζ (64) and seats (4): the number of rows, then one byte a row (up to three, 255 for a dummy or an absent row). sr = F(sr3; θ ‖ seats ‖ pid ‖ κ0 ‖ n (1)). The narrow shift is a = ExpandS(F(narrow; sr), 64 bytes), and t′ = t + A a1 + a2. Row n's word is F(word; ζ ‖ seats ‖ n ‖ build ‖ φ), bw = F(words; pid ‖ the words of all rows), and a dummy's signer seed is F(dummy; ζ ‖ seats ‖ n), one word each.

**Tries.** Try a (2 bytes) has the salt F(mask-salt; sr ‖ a), 64 bytes, and reads r from the stream F(shift; sr ‖ a) in 13-bit numbers v. In schemes 1 and 2 a polynomial takes 416 bytes, and r = v − 4096. In scheme 3 it takes 429 bytes, 264 numbers, of which the first 256 below 8188 give r = v − 4094; the try fails if there are fewer. (t1, e) = Power2Round(t + A r), with t′ in scheme 3. The try passes if t1 is in [1, 1022] and e in its range. The shifted key is planes_10(t1), 2,560 bytes in 80 words or 20 blocks of 128.

**Digest of the shifted key.** In scheme 1, kd = st_20, where st_0 = pid and st_{i+1} = SHAKE128(st_i ‖ block_i ‖ 16, n, i, 0, 0, 0, 0), 32 bytes: one Keccak call each (Lean's chain). In schemes 2 and 3, kd is H_198 of the 80 words with pid in the place of chain (Lean's kdG).

**Link witness.** r* = r and e* = e − t_lo, or in scheme 3 r* = r + a1 and e* = e − t_lo − a2, so that 2^13 t1 + e* = 2^11 h + A r*.

**Message digest.** μ = SHAKE256(kd ‖ pid ‖ φ ‖ (n + 2^16) (8), 64) in schemes 1 and 2, and SHAKE256(kd ‖ pid ‖ φ ‖ bw ‖ (n + 2^17) (7), 64) in scheme 3: 104 and 135 bytes, one Keccak call.

**Trials.** ρ″ = SHAKE256(F(coin; K0 ‖ build ‖ salt) (64) ‖ μ, 64). Trial j < 9362 reads polynomial i of its mask from SHAKE256(ρ″ ‖ (7 j + i) (2)). In schemes 1 and 2 it takes 640 bytes as 20-bit numbers v, and y = ⌈(2^19 − v)/2⌉. In scheme 3 it takes five blocks: 576 bytes give 18-bit numbers l, and each later byte below 243 gives five digits d in base 3, lowest first; y = g − l − 2^18 d. It reads on if the 104 bytes hold fewer than 52 such bytes, which happens with probability about 2^−131. c̃ = SHAKE256(μ ‖ pack_4(w1), 64) and c = SampleInBall(c̃). With x = s, or s + a in scheme 3, a trial fails at the first of these tests: SampleInBall ends within 136 bytes; |y_i + c x1_i| < g − β for i = 0..6; |Lo(A y − c x2)_k| < γ2 − β for k = 0..7.

**Signature.** z = y + c x1 + c r, u = Lo(A y − c x2) + c e, and a hint is set where Hi(A z − 2^13 c t1) ≠ w1. The device refuses unless |z| ≤ Z, −U < u ≤ U and at most ω hints are set. The signature is c̃ ‖ pack_20(2^19 − z) ‖ hints in the encoding of FIPS 204 (120 + 8 bytes): 4,672 bytes. The verifier makes the same tests, tests t1 in [1, 1022], the cap of 136 bytes and c̃, and refuses hints that are out of order or padded with nonzero bytes.

**On the wire.**

| Scheme | Request | Reply | What travels with the transaction |
|-|-|-|-|
| 1 | 1 ‖ build ‖ θ ‖ a ‖ n ‖ kd ‖ φ (164) | signature | shifted key ‖ signature: 7,232 a row |
| 2 | 2 ‖ build ‖ θ ‖ a ‖ kd ‖ m ‖ ι (195) | τ ‖ signature (4,704) | shifted key ‖ τ ‖ signature: 7,264 |
| 3 | 3 ‖ build ‖ θ ‖ ζ ‖ seats ‖ a ‖ n ‖ kd ‖ φ ‖ the words of all rows (232 + 32 a row) | signature | bw ‖ rows: 14,496 for two |

These are the signer's inputs once the device has rebuilt φ (or m and ι) from the transaction and taken the approval. The device refuses with one byte: 1 for a malformed request, 2 (followed by its own build) if the request names another build, 3 if the try fails or kd or its own word differs, 4 if the final test fails, 5 after 9,362 trials.

### The many-message key (scheme 4)

The constants and tables are those of [table_full.h](../../keys/rerandomisable-lattice-signatures/table_full.h), and a trial follows Appendix B of [the scheme's page](../../../notes/keys/rerandomisable-lattice-signatures.md).

**Parameters.** ρ* = SHAKE256("shifted-keys/matrix 6x11", 32), and (A | b0) = ExpandA(ρ*) with 6 rows and 11 columns. pid = F(pid; 4 ‖ ρ* ‖ tables ‖ net ‖ chain), where tables = F(tables; Q KK LL NR DEL DHH WW GAM WT WZ KB KC T1C R1L R1H R2L R2H LC DK DH KE SH B2S C2C CEC 512 1464 (8 each) ‖ EC MX M0 KM FZ F0 FH CS (4 each)).

**Planes of six polynomials.** Bit b of polynomial k is plane 6 b + k, and plane p of coefficient i is bit p mod 8 of byte 256 ⌊p/8⌋ + i (Lean's ManyImage.pos0). Unused bits are zero.

**Keys.** ρ′, K0, κ0 and s are as above, with 10 + 6 polynomials. t = A s1 + s2 + b0, and the export is pack_23(t) ‖ κ0, 4,480 bytes. h = ⌊(t + 32)/64⌋ and t_lo = t − 64 h. lk = H_196(F(salt; κ0 ‖ pack_6(t_lo + 32)), the 102 planes of h in 104 words).

**Draw.** sr = F(sr4; θ ‖ pid ‖ κ0 ‖ ob ‖ n), where ob names the group. The stream F(shift; sr) is read in 16-bit numbers b, and those below 65,280 give r = b mod 384 − 192. t + A r = 512 t1 + e with e in [−256, 255]. A try that fails the tests of the page's algorithm Rand takes a new θ. The 84 planes of t1 fill 2,816 bytes, and kd is scheme 1's chain on these 22 blocks. On the wire the last 256 bytes, which hold four bits each, are packed two to a byte, low nibble first: 2,688 bytes.

**Signing.** μ = SHAKE256(kd ‖ pid ‖ M ‖ (n + 3·2^16) (8), 64). co = F(coin4; pid ‖ K0 ‖ build ‖ F(mask-salt; sr) (64) ‖ μ ‖ rnd (32)), 64 bytes. Trial T < 512 reads SHAKE256(co ‖ T (2)) in 32-bit numbers: 256 for y0, pairs for y1 and y2, 256 for the steps and 6 for the exact test. The challenge is SHAKE256(μ ‖ w1 (1,536 bytes), 32). The signature is pack_12 of the low bits of z1 (3,840 bytes) and the rANS stream in the decoder's order, padded with zeros to 1,464: 5,304 bytes. A row has 7,992.

**On the wire.** The request is 4 ‖ θ ‖ ob ‖ n ‖ kd ‖ M (162 bytes). The reply is the signature and the tag F(tag; κ0 ‖ sr ‖ μ) (64): 5,368 bytes. Refusal 6 reports a weight w above the page's bound W0, or a replay that differs.

**Messages.** For group l, ob = H_26(A_l, 0, ⟨l⟩, A_{l−1}). The link's item is φ = ob for a free link, and H_26(A_l, m0, ⟨l⟩, A_{l−1}) for a bound one, where m0 is the sighash with expiry and branch set to zero. M = H_197(φ, m) (Lean's gC).
