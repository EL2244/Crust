import Aggregate.Circuit.Statement.SlotMeaning
import Aggregate.Inner.Statement.Slots
/-! # Decoding a signature from an inner proof's digest words

This module defines what the extractor needs to read one signer's digits
out of an inner proof's digest words with a trapdoor, for the ring digest
over Z_P[X]/(X^4096 + 1) (section 1 of specs/two-layer-variants.md and
section 7 of specs/extractable-digest.md). It fixes the modulus `P`, the
decoding step Lambda (`Δ`), a shard's key table, the predicate `V`, the
function `unpack`, the bounds on digits, trapdoors with their ranges, the
phase and the predicate `Ok`. It makes two statements: `c1` and `c2`
split into a part that the digest words show and a bounded remainder
(`DecSplitStmt`), and the digits of a good table on derived key rows
unpack to signatures that `V` accepts (`DecUnpackStmt`). The function
`eA` stands in for ExpandA, and `DecUnpackStmt` quantifies over every
such function. -/
open Aggregate.Circuit Aggregate.Circuit.Ring Aggregate.Circuit.Rounds

open Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Slot

namespace Aggregate.Iop.Decode

/-- The modulus `P`, the product of the two primes `qHalf 0` and `qHalf 1`. It equals q q' with q = 8,380,417 and q' =
8,257,537. -/
def P : ℤ := qHalf 0 * qHalf 1
/-- The decoding step Lambda, the floor of `P` divided by 1655. Its value is 41,813,657,675. -/
def Δ : ℤ := P / 1655

/-- Part `t` of an element `f` of the ring. Its coefficient `u` is coefficient 16 u + t of `f`. -/
def part (f : ℕ → ℤ) (t : ℕ) : ℕ → ℤ := fun u => f (16 * u + t)

/-- The element whose part `t` is `F t` for each t < 16. Its coefficient `x` is coefficient x / 16 of `F` at x mod 16. So
`ofParts` applied to the parts of `f` gives `f` back. -/
def ofParts (F : ℕ → ℕ → ℤ) : ℕ → ℤ := fun x => F (x % 16) (x / 16)

/-- Coefficient `c` of a ring element of degree below 4,096 lies in one of the parts 0 to 10. These are the parts that
hold digits. -/
def Live (c : ℕ) : Prop := c < 4096 ∧ c % 16 < 11

/-- The shown part of Z(1) at coefficient `u` of the plane block `L`, in units of 2^8. It is the number formed by bits 8
to 18 of Z(1) (planes 28 to 38), plus 2,046 times bit 19 (plane 39). The weight of bit 19 splits as 523,895 = 2^8 *
2,046 + 119, and `e1` takes the part 119. -/
def Y1 (L : ℕ → W) (u : ℕ) : ℤ := bits L 28 11 u + 2046 * plane L 39 u
/-- The remainder of `c1` at coefficient `u` of the plane block `L`. It is lo_0, plus 64 times the number formed by bits 0
to 7 of Z(1) (planes 20 to 27), plus 7,616 = 64 * 119 times bit 19 of Z(1) (plane 39). The last term is the part of
that bit's weight that `Y1` leaves out, so the bound is the allowed remainder 25,590 of section 7 of specs/extractable-digest.md. -/
def e1 (L : ℕ → W) (u : ℕ) : ℤ := loD L 0 u + 64 * bits L 20 8 u + 7616 * plane L 39 u
/-- The remainder of `c2` at coefficient `u` of the plane block `L`. It is hi_0 + 64 Z(3), as in section 1 of specs/two-layer-variants.md. -/
def e2 (L : ℕ → W) (u : ℕ) : ℤ := hiD L 0 u + 64 * Z L 3 u

/-- The key table of one shard. `nKeys` counts its keys, `pk i` holds the bytes of the key at offset `i`, and `absent`
holds the bytes of the absent key. `a i` and `b i` hold the integer coefficients of the two ring elements that form
the matrix of offset `i`. -/
structure Shard where
  nKeys : ℕ
  pk : ℕ → List Octet
  absent : List Octet
  a : ℕ → ℕ → ℤ
  b : ℕ → ℕ → ℤ

/-- The coefficients of a polynomial `f` of R_q as a function on the naturals. Coefficient `u` is that of `f` for u < 256,
and zero from 256 on. -/
def coef (f : Circuit.Poly) : ℕ → ℤ := fun u => if h : u < 256 then f ⟨u, h⟩ else 0

/-- Coefficient `u` of row 36 of the key table at offset `i`. For u < 128 and a key present at `i`, it is nibble `u` of tr
= SHAKE256(pk, 64), the low nibble of each byte first. An absent offset gives 16 for u < 128, and every offset gives 0
from 128 on. -/
def rowTR (S : Shard) (i u : ℕ) : ℤ :=
  if u < 128 then
    if i < S.nKeys then
      (((Shake.shake256 (bytesToBits (S.pk i)) 64).getD (u / 2) 0).val >>> (4 * (u % 2)) % 16 : ℕ)
    else 16
  else 0

/-- States that the key table rows of inner proof `l` are built from shard `S` at every set offset, using the absent key's
bytes from offset `S.nKeys` on. Field `keys` says that in half 0 rows 5 k + m hold the inverse NTT of `eA` on the key,
rows 30 + k hold -2^13 t1[k] mod q, and row 36 holds the nibbles of tr given by `rowTR`. Field `pairs` says that rows
37 + t and 53 + t hold part t of `S.a i` and of `S.b i` modulo the half's prime, and field `sizes` says that keys have
1,952 bytes and the messages of set offsets at most 207. -/
structure Derived (eA : List Octet → Fin 6 → Fin 5 → Ring.V) (S : Shard) (l : InnerStmt) : Prop where
  keys : ∀ i ∈ l.bm, ∀ (k : Fin 6), ∀ u < 256,
    let key := pkDecode (if i < S.nKeys then S.pk i else S.absent)
    (∀ m : Fin 5, l.R 0 i (5 * k + m) u = coef (rep (intt (eA key.1 k m))) u) ∧
      l.R 0 i (30 + k) u = coef (fun n => -2 ^ 13 * key.2 k n % q) u ∧ l.R 0 i 36 u = rowTR S i u
  pairs : ∀ π < 2, ∀ i ∈ l.bm, ∀ t < 16, ∀ u < 256,
    l.R π i (37 + t) u = part (S.a i) t u % qHalf π ∧ l.R π i (53 + t) u = part (S.b i) t u % qHalf π
  sizes : (∀ i < S.nKeys, (S.pk i).length = 1952) ∧ ∀ i ∈ l.bm, (l.M i).length ≤ 207

/-- The predicate Vf- on a key `pk`, a message `M` and a signature `σ`. It requires a key of 1,952 bytes, a message of at
most 207 bytes and a signature of 3,309 bytes, with `eA` in place of ExpandA. It then requires that Verify_internal
accepts, and that SampleInBall on the first 48 bytes of `σ` ends within the cap that the message fixes. -/
def V (eA : List Octet → Fin 6 → Fin 5 → Ring.V) (pk M σ : List Octet) : Prop :=
  pk.length = 1952 ∧ M.length ≤ 207 ∧ σ.length = 3309 ∧
    verifyInternal (fips Shake.shake256 eA) pk (bytesToBits M) σ = true ∧
    (sibCap Shake.shake256 (capOf M) (σ.take 48)).isSome = true

/-- This is Unpack of the digits `d` under the key `pk` and the message `M`, with no test on the digit bounds or on the
count of ones in h, so it never fails. It sets z_m = part m + 1024 part (5 + m) - 524,091, takes h_k as bit k of part
10, and sets c to bit 6 less bit 7 of part 10. With A given by `eA` on the key's seed, it computes mu = H(H(pk, 64) ||
M, 64), w = A z - c t1 2^13 and c~ = H(mu || w1Encode(UseHint(h, w)), 48), and returns sigEncode(c~, z, h). -/
def unpack (eA : List Octet → Fin 6 → Fin 5 → Ring.V) (pk M : List Octet) (d : ℕ → ℤ) : List Octet :=
  let z : Fin 5 → Circuit.Poly := fun m n => part d m n + 1024 * part d (5 + m) n - 524091
  let h : Hint := fun k n => (part d 10 n).toNat.testBit k
  let c : Circuit.Poly := fun n => bit ((part d 10 n).toNat.testBit 6) - bit ((part d 10 n).toNat.testBit 7)
  let μ := Shake.shake256 (bytesToBits (Shake.shake256 (bytesToBits pk) 64 ++ M)) 64
  let w := line9 (eA (pkDecode pk).1) z c (pkDecode pk).2
  sigEncode (Shake.shake256 (bytesToBits (μ ++ w1Encode fun k n => useHint (h k n) (w k n))) 48) z h

/-- The bound on the coefficients of part `i` of the digits. It is 1654 for i < 5, 1022 for parts 5 to 9, 255 for part 10
and zero above. -/
def bound (i : ℕ) : ℤ := if i < 5 then 1654 else if i < 10 then 1022 else if i = 10 then 255 else 0

/-- `Within B f` holds when each coefficient x < 4096 of `f` lies in [0, B x]. Coefficients from 4096 on are not
constrained. -/
def Within (B f : ℕ → ℤ) : Prop := ∀ x < 4096, 0 ≤ f x ∧ f x ≤ B x

/-- `Digits d` holds when `d` is an element of R_P whose coefficient x lies in [0, `bound` (x mod 16)]. So parts 0 to 4
reach at most 1654, parts 5 to 9 at most 1022, part 10 at most 255, and parts 11 to 15 are zero. -/
def Digits (d : ℕ → ℤ) : Prop := Within (fun x => bound (x % 16)) d

/-- The set of values that the noise can take at coefficient `c`: the sum over the offsets i in `bm` of `ξ i` times `d i`,
plus `v` times `r1`, less `r2`, with ring products taken by `mulX 4096`. Each `d i` runs over all digits within their
bounds. The remainders `r1` and `r2` run over all elements with coefficients in [0, 25,590] and in [0, 67,084,670]. -/
def vals (bm : Finset ℕ) (v : ℕ → ℤ) (ξ : ℕ → ℕ → ℤ) (c : ℕ) : Set ℤ :=
  {y | ∃ (d : ℕ → ℕ → ℤ) (r1 r2 : ℕ → ℤ), (∀ i ∈ bm, Digits (d i)) ∧ Within (fun _ => 25590) r1 ∧
    Within (fun _ => 67084670) r2 ∧
    y = ∑ i ∈ bm, mulX 4096 (ξ i) (d i) c + mulX 4096 v r1 c - r2 c}

/-- A trapdoor for one shard, as the decoder reads it. `star` holds the marked offset, or none. `v` holds the secret
element of R_P, and `ξ i` holds the error element of the key at offset `i`. -/
structure Trapdoor where
  star : Option ℕ
  v : ℕ → ℤ
  ξ : ℕ → ℕ → ℤ

/-- Coefficient `c` of the phase D' - v D, where D and D' are read from the digest words `clear k` of each spare slot k.
Part k of D is 2^14 Y1 + RX Z(2), and part k of D' is RX Z(4). The result is an integer, and the final difference is
not reduced modulo `P`. -/
def phase (clear : ℕ → ℕ → W) (v : ℕ → ℤ) (c : ℕ) : ℤ :=
  RX * ofParts (fun k => Z (clear k) 4) c -
    mulX 4096 v (ofParts fun k u => 2 ^ 14 * Y1 (clear k) u + RX * Z (clear k) 2 u) c

/-- At each coefficient `c` in parts 0 to 10, the phase of the digest words of `l` less `Δ * d c` is congruent modulo `P`
to an integer `y` in the range of the noise. That is, `y` lies between two elements of `vals` for the bitmap of `l`
and the trapdoor `ce`, ends included. -/
def InRanges (l : InnerStmt) (ce : Trapdoor) (d : ℕ → ℤ) : Prop :=
  ∀ c, Live c → ∃ y, (∃ y₀ ∈ vals l.bm ce.v ce.ξ c, y₀ ≤ y) ∧
    (∃ y₁ ∈ vals l.bm ce.v ce.ξ c, y ≤ y₁) ∧ phase l.clear ce.v c - Δ * d c ≡ y [ZMOD P]

/-- Some digits `d` within their bounds satisfy `InRanges` for the inner proof's data `l` and the trapdoor `ce`. If the
trapdoor marks no set offset of the bitmap, then `d` is zero. If it marks a set offset `j`, then `V` accepts the
unpacking of `d` under the key and the message of `j`. -/
def Ok (eA : List Octet → Fin 6 → Fin 5 → Ring.V) (S : Shard) (l : InnerStmt) (ce : Trapdoor) : Prop :=
  ∃ d, Digits d ∧ InRanges l ce d ∧ ((∀ j ∈ l.bm, ce.star ≠ some j) → ∀ x < 4096, d x = 0) ∧
    ∀ j ∈ l.bm, ce.star = some j → V eA (S.pk j) (l.M j) (unpack eA (S.pk j) (l.M j) d)

/-- Let `L` be a plane block and `clear` digest words that show it, in the sense of `Shows L clear`, and let `u` < 256.
Then `c1 L u` equals 2^14 `Y1` + `RX` Z(2) read from `clear`, plus the remainder `e1 L u`, which lies in [0, 25,590].
Also `c2 L u` equals `RX` Z(4) read from `clear`, plus the remainder `e2 L u`, which lies in [0, 67,084,670]. Both
equations hold over the integers, with no reduction modulo `P`. -/
def DecSplitStmt : Prop :=
  ∀ (L clear : ℕ → W), Shows L clear → ∀ u < 256,
    c1 L u = 2 ^ 14 * Y1 clear u + RX * Z clear 2 u + e1 L u ∧ 0 ≤ e1 L u ∧ e1 L u ≤ 25590 ∧
    c2 L u = RX * Z clear 4 u + e2 L u ∧ 0 ≤ e2 L u ∧ e2 L u ≤ 67084670

/-- Claims that the digits in an inner proof's table unpack to accepted signatures. Assume that the key table of `l` is
built from shard `S` (`Derived eA S l`) and that `l.Good T` holds for the table `T`. Then every set offset `j` of
`l.bm` lies below `S.nKeys`, so it holds no absent key. Moreover `V` accepts `unpack` of the digits that `T` holds in
slot `l.slot j`, on the key `S.pk j` and the message `l.M j`. -/
def DecUnpackStmt : Prop :=
  ∀ (eA : List Octet → Fin 6 → Fin 5 → Ring.V) (S : Shard) (l : InnerStmt) (T : ℕ → ℕ → W),
    Derived eA S l → l.Good T → ∀ j ∈ l.bm, j < S.nKeys ∧
    V eA (S.pk j) (l.M j) (unpack eA (S.pk j) (l.M j) (ofParts (digit (blk (T (l.slot j))))))

end Aggregate.Iop.Decode
