import Graupel.LockHides.Proof.Lead
import Graupel.Statement.Circuit.LastStage
/-! # Graupel's circuit: slots, look-up polynomials and lifts

Plaintexts lie in `RingSk` modulo π ^ e, where π (written `tp`) is a factor of 769 and e is 1 or 4. This ring is a
product of 15,360 slots, each a copy of ℤ[√7] modulo 769 ^ e, whose elements y₀ + y₁ √7 are written as pairs. The file
names the slots and gives the data that the program reads. Polynomials modulo 769 look up which run of a step map or
which quarter holds a residue. Further polynomials turn the number of the run, known modulo 769, into the value of the
step map modulo 769 ^ 4. Their coefficients are those that the reference code computes, reduced and written out, and
`Tables` states what they give.

The propositions of the file are steps of the proof that the program computes the block in the clear. They speak of no
ciphertext or noise, and of neither sk nor ok. The signing key enters `Sbar` alone, as an arbitrary vector. -/
open Graupel.Proof.Rows
noncomputable section
namespace Graupel.Proof.Noise.Slots
open Classical Finset Function Polynomial Graupel.Proof.Rows
open Graupel.RingOk (zeta7)

/-- A slot (z, m, a), with z below 3, m below 20 and a below 256. The slot row (z, m) holds the 256 slots with these z and
m. -/
abbrev Slot := Fin 3 × Spot
/-- One pair modulo 769 ^ 4 for each slot. -/
abbrev Values := Slot → PairRing
/-- Power `e` of the root of unity of order 512 from which the values of X at the slots are taken. -/
def point (e : ℕ) : PairRing := ((⟨7, 1⟩ : PairRing) ^ (3 * 769 ^ 6 * 385)) ^ e
/-- The value at slot `s` of the element with given coefficients: ζ₅, X, ζ₇ and ζ₁₁ are set to the roots of unity that the
slot names. -/
def valueAt (s : Slot) : Parts → PairRing := partsValue (pairRoot (77 * 2 ^ (1 + 2 * (s.2.1.val / 10)))) (point (slotExponent s.2.2))
  (pairRoot (55 * 3 ^ (2 * s.1.val))) (pairRoot (35 * 2 ^ (s.2.1.val % 10)))
/-- The values of `y` at all slots. The coefficients of `y` are found by choice, as a preimage under `RingSk.element`. -/
def slots (y : RingSk) : Values := fun s => valueAt s (invFun RingSk.element y)
/-- A pair modulo 769 ^ 4, read modulo 769. -/
def low (x : PairRing) : FieldP2 := ⟨x.re.val, x.im.val⟩
/-- The site of the generator that holds the slot. Used in the proof alone. -/
def site (s : Slot) : Site := (⟨20 * s.1 + s.2.1, by omega⟩, ⟨16 * (s.2.2 / 128) + s.2.2 % 16, by omega⟩)
/-- The number of the slot among the eight slots of its site. Used in the proof alone. -/
def step (s : Slot) : Fin 8 := ⟨s.2.2 % 128 / 16, by omega⟩
/-- The map to values at the slots is a map of rings. Used in the proof alone. -/
def Maps : Prop := ∃ φ : RingSk →+* Values, ∀ y, φ y = slots y
/-- Modulo 769 the value at a slot is the one that the generator's seed reads, and slots match pairs of a site and a
number one to one. Used in the proof alone. -/
def Over : Prop := (∀ s v, low (slots (RingSk.element v) s) = slotValue (site s) (step s) v) ∧ Bijective fun s => (site s, step s)
/-- For `e` up to 4, all values of `y` are multiples of 769 ^ e exactly if π ^ e divides `y`. Used in the proof alone. -/
def Apart : Prop := ∀ e ≤ 4, ∀ y, (769 : Values) ^ e ∣ slots y ↔ Rows.tp ^ e ∣ y
/-- Each choice of values at the slots comes from some element. Used in the proof alone. -/
def Onto : Prop := Surjective slots
/-- The values at each slot of X, of the square root of -7 in ℤ[ζ₇], of π, and of `cof`, the fourth power of the image of
π under ζ₅ ↦ ζ₅². Used in the proof alone. -/
def Named : Prop := ∀ s : Slot, slots (RingSk.ofOk RingOk.X) s = point (slotExponent s.2.2) ∧
  slots (∑ b ∈ range 6, (-1) ^ b * RingSk.ofOk zeta7 ^ 3 ^ b) s = ⟨0, pairDelta⟩ ∧
  (∃ u : ℕ, 7 * u % 769 = 1 ∧ slots Rows.tp s = 769 * u) ∧ slots cof s = ⟨keyRowCofactor, 0⟩
/-- How the automorphism of each switching key moves values between slots. The Frobenius map keeps each slot and
conjugates its value. Used in the proof alone. -/
def Moves : Prop := ∀ y (z : Fin 3) (s : Spot), let moved (n : Name) := slots (n.map y) (z, s)
  (∀ k : Fin 9, moved (.rs k) = slots y (z, partner k s)) ∧
  (∀ i : Fin 10, 1 ≤ i.val → i.val ≤ 5 → moved (.gol i) = slots y (z, shiftRow i s)) ∧
  moved .z2 = slots y (z + 1, s) ∧ moved .z4 = slots y (z + 2, s) ∧ moved (.dealt 2) = slots y (z, s.1, rotate s.2 16) ∧
  moved (.made 1) = slots y (z, s.1, rotate s.2 96) ∧ moved .frob = star (slots y (z, s)) ∧
  moved (.dealt 5) = slots y (z, partner 0 s) ∧ moved (.dealt 6) = slots y (z, shiftRow 1 s) ∧
  moved (.dealt 7) = slots y (z + 1, partner 7 s)

/-- The widths of the 15 runs of each step map. -/
def widths : Fin 2 → List ℕ := ![[36, 28, 26, 27, 38, 17, 35, 26, 26, 21, 19, 17, 19, 17, 16],
  [40, 36, 32, 32, 28, 28, 24, 24, 20, 20, 20, 16, 16, 16, 16]]
/-- The values of each step map on its 15 runs. Used in the proof alone. -/
def heights : Fin 2 → List ℕ := ![[14, 7, 4, 7, 10, 16, 22, 24, 26, 31, 27, 32, 32, 40, 137],
  [27, 21, 25, 41, 49, 68, 77, 63, 75, 99, 112, 134, 137, 202, 140]]
/-- The number of the run of step map `t` that holds the size `n`, which is 0 for sizes up to 16. -/
def cellOf (t : Fin 2) (n : ℕ) : ℕ := (List.range 15).countP fun c => 16 + ((widths t).take c).sum < n
/-- The number of the run of a residue, with the residue's sign. Used in the proof alone. -/
def signed (t : Fin 2) (φ : ZP) : ℤ := φ.valMinAbs.sign * cellOf t φ.valMinAbs.natAbs
/-- The value of step map `t` on the run with the signed number `s`. Used in the proof alone. -/
def height (t : Fin 2) (s : ℤ) : ℤ := s.sign * (heights t).getD (s.natAbs - 1) 0
/-- Signed numbers lie in [-15, 15], and the value at the signed number of a residue is the step map at that residue. Used
in the proof alone. -/
def Cells : Prop := ∀ t φ, |signed t φ| ≤ 15 ∧ height t (signed t φ) = ![step0, step1] t φ
/-- The polynomial modulo 769 with the value `cellOf t a / a` at a ^ 2, for a from 1 to 384. So φ times its value at φ ^ 2
is the signed number of the run of φ. -/
def cellPoly (t : Fin 2) : ZP[X] := Lagrange.interpolate (Icc 1 384) (fun a : ℕ => (a : ZP) ^ 2) fun a => cellOf t a * (a : ZP)⁻¹
/-- The polynomial modulo 769 with the value 707 ^ h at a ^ 2, for a from 0 to 384, where h is the quarter of a. The
residue 707 is a square root of -1. -/
def signPoly : ZP[X] := Lagrange.interpolate (range 385) (fun a : ℕ => (a : ZP) ^ 2) fun a => 707 ^ ((a - 1) / 96)
/-- The two kinds of polynomials have degrees under 384 and 385, and they give the signed number and 707 ^ h at each
residue. Used in the proof alone. -/
def Looks : Prop := (∀ t, (cellPoly t).degree < 384 ∧ ∀ φ, φ * (cellPoly t).eval (φ ^ 2) = signed t φ) ∧
  signPoly.degree < 385 ∧ ∀ φ, signPoly.eval (φ ^ 2) = 707 ^ (quarter φ).toNat
/-- If e is 1 or -1 modulo 769, the polynomial 35 e - 35 e ^ 3 + 21 e ^ 5 - 5 e ^ 7 gives 16 times that sign modulo 769 ^
4. Used in the proof alone. -/
def Signs : Prop := ∀ (x : ℤ) (e : PairRing), x = 1 ∨ x = -1 → 769 ∣ e - x →
  e ^ 4 * (21 * e - 5 * e ^ 3) + (35 * e - 35 * e ^ 3) = 16 * x
/-- The coefficients of four polynomials a₀ to a₃ for each step map, from the constant term up, with those of a_j reduced
modulo 769 ^ (4 - j). -/
def lifts : Fin 2 → Fin 4 → List ℕ := ![![[41109836308, 116948604264, 340110195421, 102226921148, 326204155593, 303499475333, 282778374226, 195338137434,
    339428749616, 279016383186, 140052938869, 310548564182, 323230180940, 105391678521, 291194128183, 0],
  [82118666, 156339993, 234004527, 156829780, 240777119, 175551495, 137640195, 246152286, 169396753, 148153679, 263149239,
    354693836, 147803070, 29529231, 294860465, 215307381],
  [413091, 366256, 482971, 264613, 416257, 570600, 156327, 372350, 377863, 313401, 140179, 571823, 534224, 36383, 251020, 0],
  [20, 613, 303, 468, 31, 712, 110, 348, 594, 193, 509, 400, 252, 158, 453, 403]],
  ![[153151568601, 286203524918, 156763400056, 34448242568, 341530487415, 323174587895, 176173742898, 271228296837,
    52521744233, 95592210926, 189091230074, 230827666522, 2127786913, 151741419315, 333086749424, 0],
  [65791477, 368508931, 45700859, 91090272, 108752696, 226941156, 410366304, 334774454, 361603510, 149580644, 24103978,
    417356767, 8738172, 149328020, 294921408, 33924615],
  [65392, 218999, 277626, 527323, 176512, 447242, 562832, 505016, 431004, 229868, 540707, 273737, 201414, 112948, 275863, 0],
  [104, 221, 720, 364, 368, 191, 324, 551, 562, 523, 648, 155, 594, 709, 109, 523]]]
/-- The value at `z` of the polynomial with the coefficients `c`, from the constant term up. Used in the proof alone. -/
def horner {B : Type} [CommRing B] (c : List ℕ) (z : B) : B := c.foldr (fun k y => y * z + k) 0
/-- The product w(y) of y - s over s from -15 to 15. Used in the proof alone. -/
def zeros {B : Type} [CommRing B] (y : B) : B := (List.range' 1 15).foldr (fun (r : ℕ) w => w * (y * y - r * r)) y
/-- If y equals a signed number s in [-15, 15] modulo 769, then w² (w a₃ + y a₂) + w a₁ + y a₀ is the value of the step
map on the run that s names, modulo 769 ^ 4. Here w = w(y), each a_j is read at y ^ 2, and a_j need only be right
modulo 769 ^ (4 - j). Used in the proof alone. -/
def Tables : Prop := ∀ t (s : ℤ) (y : PairRing) (p : Fin 4 → PairRing), |s| ≤ 15 → 769 ∣ y - s →
  (∀ j, 769 ^ (4 - j.val) ∣ p j - horner (lifts t j) (y * y)) →
  zeros y * zeros y * (zeros y * p 3 + y * p 2) + zeros y * p 1 + y * p 0 = height t s

/-- The value at position `a` of a slot row of the polynomial in X with the coefficients `c`. Used in the proof alone. -/
def spell (c : Fin 256 → PairRing) (a : Fin 256) : PairRing := ∑ i, c i * point (slotExponent a * i)
/-- Coefficient `i` of the polynomial in X that has the values `f` at the 256 positions of a slot row. Used by `onRow` and in the proof
alone. -/
def coef (f : Fin 256 → PairRing) (i : Fin 256) : PairRing := (256 : ZMod P4)⁻¹ • ∑ a, f a * point (slotExponent a * (512 - i))
/-- `coef` inverts `spell`. Used in the proof alone. -/
def Inverse : Prop := ∀ c, coef (spell c) = c
/-- `spell` turns the product modulo X ^ 256 + 1 into the product at each position. Used in the proof alone. -/
def Times : Prop := ∀ f g : Fin 256 → ℤ, spell (f ·) * spell (g ·) = spell (polyMul f g ·)
/-- The number 60 a + 10 b + c by which the read-out weights name the slot row (z, m), for a = 1 + 2 ⌊m / 10⌋, b = 2 z and
c = m mod 10. Used in the proof alone. -/
def row (r : Fin 3 × Fin 20) : ℕ := slotRow r.2 + 20 * r.1
/-- The coefficients of the polynomial that `y` holds on the slot row `r`. -/
def onRow (y : RingSk) (r : Fin 3 × Fin 20) : Fin 256 → PairRing := coef fun a => slots y (r.1, r.2, a)
/-- The weights for a set of slot rows read one coordinate of the sum of these rows, times `scale` and divided by the
factor `F`, and for the second coordinate also by `pairDelta`. Used in the proof alone. -/
def Some : Prop := ∀ (rows : Finset (Fin 3 × Fin 20)) (part : ℕ) (scale F : ZMod P4) y I (x : Fin 256 → ℤ), IsUnit F →
  (∀ i ∈ I, F * pairDelta ^ part * x i = scale * ∑ r ∈ rows, if part = 0 then (onRow y r i).re else (onRow y r i).im) →
  Shows (weightsAt (rows.image row) part scale F) Q y I x
/-- The weights that read a polynomial of the nonce are those for one slot row. Used in the proof alone. -/
def Single : Prop := ∀ (k : Fin 7) j, (fun t : Fin 60 => readWeights k j t) =
  weightsAt {(nonceSource k j).2.1} (nonceSource k j).2.2 (32876 * if j.val < 5 then 6 else 1) keyRowFactor
/-- The weights 1 read twice the first coordinate of the sum of all 60 slot rows, times the constant `keyRowCofactor` and
divided by Q. Used in the proof alone. -/
def All : Prop := ∀ y I (x : Fin 256 → ℤ), (∀ i ∈ I, (Q * x i : ZMod P4) = 2 * keyRowCofactor * ∑ r, (onRow y r i).re) → Shows 1 Q y I x
/-- The value on the slot row `r` of the factor (i, j) of the key rows. It is 0 off the slot row that holds polynomial `j`
of the nonce, in attempt `i` for `i` below 3 and else in attempt 6. For `i` = 3 and 4 it is 0 on all rows unless that
polynomial lies in ciphertext i - 3 of the nonces. Used in the proof alone. -/
def sbarAt (i : Fin 5) (j : Fin 11) (r : Fin 3 × Fin 20) : PairRing := let x := nonceSource (if i.val < 3 then i.val else 6) j
  if 3 ≤ i.val ∧ x.1 ≠ i.val - 3 ∨ x.2.1 ≠ row r then 0 else
    let v : ZMod P4 := Q * chainPrime 7 * 40 * (if 5 ≤ j.val then 6 else 1) * (2 * keyRowCofactor * keyRowFactor * (7 * pairDelta) ^ x.2.2)⁻¹
    if x.2.2 = 0 then ⟨v, 0⟩ else ⟨0, v⟩
/-- At each slot, `keyRowSum i s` is the sum over `j` of `sbarAt i j` times the conjugate of polynomial `j` of the signing
key. Key row `i` encrypts this element divided by π ^ 4. Used in the proof alone. -/
def Sbar : Prop := ∀ i s r a, slots (RingSk.element (keyRowSum i s)) (r.1, r.2, a) = ∑ j, sbarAt i j r * spell (polyConj (keyPolynomial s j) ·) a

/-- All propositions of this file. Used in the proof alone. -/
def First : Prop := (Maps ∧ Over ∧ Apart ∧ Onto ∧ Named ∧ Moves) ∧ (Cells ∧ Looks ∧ Signs ∧ Tables) ∧
  Inverse ∧ Times ∧ Some ∧ Single ∧ All ∧ Sbar
end Graupel.Proof.Noise.Slots
