import ExactSeeds.Statement.Circuits
import ExactSeeds.Statement.Sorting
import ExactSeeds.Statement.Views
/-! # A filter ahead of the message: the hole and the bits that open

A coefficient that lies very near a bound of FIPS 204's norm tests fails for nearly every
challenge. The *hole* of radius `r` is a set of `2r` distances around the cut. A batch drops each place of a nonce that lies in it, and each
attempt whose low part has a place in it.

This file holds the hole, the count `x(e)` of its values that pass, the two kinds of bit that open in a batch and the tests with no trim. All claims are on
values and on true gates, with the terms of
`ExactSeeds/Statement/Values`, `Circuits` and `Sorting`. The comparisons with `r` are bits on the six low digits, and no circuit for them is
written. Left out: the circuit of the key test, blinds and locks, the draw at a spoil, and the join of marks
into one element of a field. -/
noncomputable section
namespace ExactSeeds.Filter
open Classical Finset Common
open Lines (Bit num agree)
open Sorter (Layout)
open scoped BigOperators

/-! ## The hole -/

/-- The hole of the low part: distances in `[-r, r - 1]`. -/
def HoleW (r : ℕ) (w : Fq) : Prop := -(r : ℤ) ≤ distW w ∧ distW w ≤ r - 1
/-- The hole of the nonce: distances in `[-r + 1, r]`. -/
def HoleY (r : ℕ) (y : ℤ) : Prop := -(r : ℤ) + 1 ≤ distY y ∧ distY y ≤ r
/-- `x(e)`. -/
def x (r : ℕ) (e : ℤ) : ℤ := max 0 (e - 197 + r) + max 0 (r - 196 - e)
/-- The uniform distribution on `n` polynomials with coefficients in `Y' = [-γ₁ + 1 + r, γ₁ - r]`. -/
abbrev short (r n : ℕ) : PMF (Vec n ℤ) := boxInt n (-524287 + r) (1048575 - 2 * r)
/-- The attempt is kept: its low part has no place in the hole, no lone point and no overflow. -/
def Kept (σ : Sorting 6) (r : ℕ) (w : Vec 6 Fq) : Prop :=
  (∀ k, ¬ HoleW r (w k)) ∧ (∀ k, kindW (w k) ≠ .lone) ∧ ¬ σ.Over (near (leakW w 0))

/-! ## The bits -/

/-- The bit of a statement on public or opened values. -/
def bitOf (p : Prop) : Bit := if p then 1 else 0
/-- The complements of digits 6, 7 and 8. -/
def highZero (v : Sorter.Row) : Bit := (1 + v 6) * (1 + v 7) * (1 + v 8)
/-- The bit that opens at a place of a nonce with the digits `u`: the flag, the complements of `v₆, v₇, v₈` and `[v mod 64 < r]`, where `vᵢ` is
digit `i` plus the side. -/
def nonceBit (r : ℕ) (u : Sorter.Row) : Bit :=
  let v : Sorter.Row := fun i => u i + u 19
  agree u 9 19 * highZero v * bitOf (num 6 v < r)
/-- The bit `ι` for a slot with the bit `ν` and the payload `p`, which has the borrow at 9 and the side at 10. -/
def slotBit (r : ℕ) (ν : Bit) (p : Sorter.Row) : Bit :=
  let v : Sorter.Row := fun i => p i + p 10
  ν * highZero v * (bitOf (num 6 v < r) + p 9 * bitOf (num 6 v = r))
/-- The drop bit. -/
def dropBit (r : ℕ) (T : Layout) (φ : Sorter.Row) (pay : ℕ → Sorter.Row) : Bit :=
  1 + T.ok φ * ∏ j ∈ range T.slots, (1 + slotBit r (T.nu φ j) (T.got φ pay j))
/-- The mark of slot `j` with no trim, on the value `v` that its table reads. If `first` holds, the first slot adds `1 + ok`. -/
def plainMark (T : Layout) (φ : Sorter.Row) (first : Bool) (j : ℕ) (v : Fp) : Bit :=
  (if first ∧ j = 0 then 1 + T.ok φ else 0) + T.nu φ j * bitOf (Table v)

/-! ## The claims -/

/-- A coefficient of the nonce lies outside the hole exactly if it lies in `Y'`. -/
def Outside : Prop := ∀ (r : ℕ) (y : ℤ), -524287 ≤ y → y ≤ 524288 → r ≤ 524287 →
  (¬ HoleY r y ↔ -524287 + r ≤ y ∧ y ≤ 524288 - r)
/-- `x(e)` counts the values of the hole of the low part that pass at the shift `e`, and `x(-e)` those of the nonce. It is convex, at most `r`, and
zero for `|e| ≤ 196 - r`. -/
def Counts : Prop := ∀ r : ℕ, r ≤ 196 →
  (∀ e : ℤ, |e| ≤ 196 → (#{a ∈ Icc (-(r : ℤ)) (r - 1) | 196 < |a + e|} : ℤ) = x r e ∧
    (#{a ∈ Icc (-(r : ℤ) + 1) r | 196 < |a + e|} : ℤ) = x r (-e) ∧ 0 ≤ x r e ∧ x r e ≤ r) ∧
  (∀ e, 2 * x r e ≤ x r (e - 1) + x r (e + 1)) ∧ ∀ e : ℤ, |e| ≤ 196 - r → x r e = 0
/-- **The bit of a nonce,** at a place whose top is not zero, says that the low 20 digits `U` have `U < r` or `U ≥ 2^20 - r`, which is the hole. Given
the top and the bit 0, the place is uniform on `Y'`. -/
def NonceBit : Prop := ∀ r k : ℕ, r ≤ 64 →
  (∀ s h u, Lines.NonceFits k s h u → h ≠ 0 →
    (nonceBit r u = 1 ↔ num 20 u < r ∨ 2 ^ 20 - r ≤ num 20 u) ∧ (nonceBit r u = 1 ↔ HoleY r (Lines.nonceOf k s))) ∧
  (8191 ≤ k → k ≤ 2 ^ 20 → ∀ h, 1 ≤ h → h ≤ 7 →
    (given (unif Fq) fun s => Lines.window k s = h ∧ ¬ HoleY r (Lines.nonceOf k s)).map (Lines.nonceOf k) =
      interval (-524287 + r) (1048575 - 2 * r))
/-- **The drop bit.** Let the flags be 1 on the near places, and let each payload there name the distance, with no borrow on side 1, under
either name of the fold. Then the bit is 0 exactly if the attempt is kept. -/
def DropBit : Prop := ∀ (r : ℕ) (T : Layout) (w : Vec 6 Fq) (φ : Sorter.Row) (pay : ℕ → Sorter.Row), 1 ≤ r → r ≤ 63 → 6 * 256 = 8 * T.size →
  (∀ i : Fin (6 * 256), φ i = 1 ↔ kindW (w i) ≠ .far) →
  (∀ i : Fin (6 * 256), kindW (w i) ≠ .far → Sorter.value (pay i) = distW (w i) + 512 ∧ (pay i 10 = 1 → pay i 9 = 0)) →
  (dropBit r T φ pay = 0 ↔ Kept (T.sorting 6) r w)
/-- **No trim.** Let the slot of each near place read `a + e` modulo `p`, for shifts of size at most 196. On a low part that is kept, all marks are 0
exactly if FIPS 204's test on the low bits passes. On a part of the nonce, all marks are 0 exactly if it does not overflow and the test on
`z` passes. These are the conditions `Sorting.Clear` of the form with a trim, so `ExactSeeds.Exact` gives the release. -/
def NoTrim : Prop :=
  (∀ (r : ℕ) (T : Layout) (w : Vec 6 Fq) (e : Vec 6 ℤ) (φ : Sorter.Row) (v : ℕ → Fp), 6 * 256 = 8 * T.size → (∀ k, |e k| ≤ 196) →
    (∀ i : Fin (6 * 256), φ i = 1 ↔ kindW (w i) ≠ .far) →
    (∀ i, kindW (w i) ≠ .far → v #{i' ∈ near (leakW w e) | i' < i} = ((distW (w i) + e i : ℤ) : Fp)) → Kept (T.sorting 6) r w →
    ((∀ j < T.slots, plainMark T φ false j (v j) = 0) ↔ ∀ k, |(decompose (w k - e k)).2| < 261888 - 196) ∧
    ((∀ j < T.slots, plainMark T φ false j (v j) = 0) ↔ (T.sorting 6).Clear (leakW w e))) ∧
  ∀ (n : ℕ) (T : Layout) (y e : Vec n ℤ) (φ : Sorter.Row) (v : ℕ → Fp), n * 256 = 8 * T.size → (∀ i, |e i| ≤ 196) →
    (∀ i, -524287 ≤ y i ∧ y i ≤ 524288) → (∀ i : Fin (n * 256), φ i = 1 ↔ kindY (y i) ≠ .far) →
    (∀ i, kindY (y i) ≠ .far → v #{i' ∈ near (leakY y e) | i' < i} = ((distY (y i) + e i : ℤ) : Fp)) →
    ((∀ j < T.slots, plainMark T φ true j (v j) = 0) ↔
      ¬ (T.sorting n).Over (near (leakY y e)) ∧ ∀ i, |y i + e i| < 524288 - 196) ∧
    ((∀ j < T.slots, plainMark T φ true j (v j) = 0) ↔ (T.sorting n).Clear (leakY y e))
end ExactSeeds.Filter
