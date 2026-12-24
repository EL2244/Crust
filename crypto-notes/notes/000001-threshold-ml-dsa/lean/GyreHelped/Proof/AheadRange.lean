import GyreHelped.Statement.Ahead
import GyreHelped.Proof.HandoffTools
import Common.Tools.Mean
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.NormNum.LegendreSymbol
/-! # The range test

The product that a range test opens is `t² (296 + S)(941781 + S')`. Modulo `q`, the numbers `296, …, 305` are squares and
`306` is not, while `941781, …, 941803` are not squares and `941804` is. Since `S' ≤ S + 13`, the product is a square
exactly when `S = 10` and `S' < 23`, that is, when the ten high bits are all one and some low bit is one. That is the case
exactly when the value of the bits is at least `q = 2²³ - 2¹³ + 1`. Two nonzero elements of one square class differ by a
square factor `w²`, and multiplying a uniform nonzero coin by `w` keeps its law, so the law of the product depends on the
bits through the verdict alone. -/
noncomputable section
namespace GyreHelped.Ahead
open Classical Finset Function Common
open scoped BigOperators

namespace RangeTest

/-- The number of ones among the ten high bits. -/
abbrev highOnes (b : Fin 23 → Bool) : ℕ := #{i : Fin 23 | 13 ≤ i.val ∧ b i}
/-- The number of zeros among the thirteen low bits. -/
abbrev lowZeros (b : Fin 23 → Bool) : ℕ := #{i : Fin 23 | i.val < 13 ∧ b i = false}

/-- The value of 23 bits is at least `q` exactly when the high bits are all one and some low bit is one. -/
theorem counts (b : Fin 23 → Bool) :
    highOnes b ≤ 10 ∧ lowZeros b ≤ 13 ∧ (value b < q ↔ ¬ (highOnes b = 10 ∧ lowZeros b < 13)) := by
  obtain ⟨x, hx⟩ : ∃ x : Fin 23 → ℕ, ∀ i, x i = if b i then 1 else 0 := ⟨_, fun _ => rfl⟩
  have h1 : ∀ i, x i ≤ 1 := fun i => by rw [hx]; split <;> simp
  have hv : value b = ∑ i : Fin 23, 2 ^ (i : ℕ) * x i :=
    Finset.sum_congr rfl fun i _ => by rw [hx]; split <;> simp
  have hh : highOnes b = ∑ i : Fin 23, if 13 ≤ i.val then x i else 0 := by
    rw [highOnes, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hx]
    by_cases h : 13 ≤ i.val <;> cases b i <;> simp [h]
  have hl : lowZeros b + ∑ i : Fin 23, (if i.val < 13 then x i else 0) = ∑ i : Fin 23, if i.val < 13 then 1 else 0 := by
    rw [lowZeros, Finset.card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hx]
    by_cases h : i.val < 13 <;> cases b i <;> simp [h]
  rw [hv]
  generalize highOnes b = S at *
  generalize lowZeros b = Z at *
  clear hx hv
  simp only [Fin.sum_univ_succ, Fin.forall_fin_succ, Fin.val_succ, Fin.val_zero, Finset.univ_eq_empty, Finset.sum_empty,
    IsEmpty.forall_iff] at h1 hh hl ⊢
  norm_num at h1 hh hl ⊢
  omega

/-- The Jacobi symbols of `296, …, 306` modulo `q`. -/
theorem jacobi_high (S : ℕ) (h : S ≤ 10) : jacobiSym (296 + S) q = if S = 10 then -1 else 1 := by
  interval_cases S <;> norm_num [q]

/-- The Jacobi symbols of `941781, …, 941804` modulo `q`. -/
theorem jacobi_low (S : ℕ) (h : S ≤ 23) : jacobiSym (941781 + S) q = if S = 23 then 1 else -1 := by
  interval_cases S <;> norm_num [q]

/-- The factor of the product that the bits fix: `(296 + S)(941781 + S')`. -/
def factor (b : Fin 23 → Bool) : Fq := (296 + (highOnes b : ℕ)) * (941781 + (highOnes b + lowZeros b : ℕ))

theorem rangeProduct_eq (b : Fin 23 → Bool) (t : Fq) : rangeProduct b t = t ^ 2 * factor b := by
  rw [rangeProduct, factor, mul_assoc]

theorem factor_cast (b : Fin 23 → Bool) :
    factor b = (((296 + (highOnes b : ℕ) : ℤ) * (941781 + (highOnes b + lowZeros b : ℕ) : ℤ) : ℤ) : Fq) := by
  rw [factor]
  push_cast
  ring

/-- The Jacobi symbol of the factor is `-1` if the value is below `q`, and `1` if not. -/
theorem jacobi_factor (b : Fin 23 → Bool) :
    jacobiSym ((296 + (highOnes b : ℕ) : ℤ) * (941781 + (highOnes b + lowZeros b : ℕ) : ℤ)) q =
      if value b < q then -1 else 1 := by
  obtain ⟨h1, h2, h3⟩ := counts b
  rw [jacobiSym.mul_left, jacobi_high _ h1, jacobi_low _ (by omega)]
  by_cases hv : value b < q
  · have := h3.1 hv
    rw [if_pos hv]
    split_ifs <;> omega
  · have := mt h3.2 hv
    rw [if_neg hv]
    split_ifs <;> omega

/-- The factor is a square exactly when the value is at least `q`. -/
theorem isSquare_factor (b : Fin 23 → Bool) : IsSquare (factor b) ↔ ¬ value b < q := by
  rw [factor_cast, ← not_iff_not, ← ZMod.nonsquare_iff_jacobiSym_eq_neg_one, jacobi_factor, not_not]
  split_ifs with h <;> simp [h]

/-- The factor is not zero. -/
theorem factor_ne_zero (b : Fin 23 → Bool) : factor b ≠ 0 := by
  obtain ⟨h1, h2, -⟩ := counts b
  have key (n : ℕ) (h0 : 0 < n) (hq : n < q) : (n : Fq) ≠ 0 := fun e =>
    absurd (Nat.le_of_dvd h0 ((ZMod.natCast_eq_zero_iff n q).1 e)) (not_le.2 hq)
  have a := key (296 + highOnes b) (by omega) (by simp only [q]; omega)
  have c := key (941781 + (highOnes b + lowZeros b)) (by omega) (by simp only [q]; omega)
  rw [factor]
  push_cast at a c ⊢
  exact mul_ne_zero a c

/-- A nonzero square factor does not change whether an element is a square. -/
theorem isSquare_sq_mul {t : Fq} (ht : t ≠ 0) (x : Fq) : IsSquare (t ^ 2 * x) ↔ IsSquare x := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r / t, ?_⟩
    field_simp
    linear_combination hr
  · rintro ⟨r, rfl⟩
    exact ⟨t * r, by ring⟩

/-- Two nonzero elements of one square class differ by a nonzero square factor. -/
theorem exists_sq_factor {x y : Fq} (hx : x ≠ 0) (hy : y ≠ 0) (h : IsSquare x ↔ IsSquare y) :
    ∃ w : Fq, w ≠ 0 ∧ y = w ^ 2 * x := by
  have hs : IsSquare (x * y) := by
    rw [← quadraticChar_one_iff_isSquare (mul_ne_zero hx hy), map_mul]
    by_cases sx : IsSquare x
    · rw [(quadraticChar_one_iff_isSquare hx).2 sx, (quadraticChar_one_iff_isSquare hy).2 (h.1 sx), mul_one]
    · rw [quadraticChar_neg_one_iff_not_isSquare.2 sx, quadraticChar_neg_one_iff_not_isSquare.2 (mt h.2 sx)]
      norm_num
  obtain ⟨r, hr⟩ := hs
  have hr0 : r ≠ 0 := fun e => mul_ne_zero hx hy (by rw [hr, e, mul_zero])
  refine ⟨r / x, div_ne_zero hr0 hx, ?_⟩
  field_simp
  linear_combination hr

/-- A bijection of the draws keeps the law of a map of a uniform draw. -/
theorem unif_map_comp_equiv {α β : Type} {_ : Fintype α} {_ : Nonempty α} (e : α ≃ α) (f : α → β) :
    (unif α).map (f ∘ e) = (unif α).map f := by
  rw [← PMF.map_comp, unif_map_equiv]

/-- Multiplying a uniform nonzero element by a fixed nonzero element keeps its law. -/
theorem nonzero_map_mul {w : Fq} (hw : w ≠ 0) : nonzero.map (· * w) = nonzero := by
  have : Nonempty {a : Fq // a ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  let e : {a : Fq // a ≠ 0} ≃ {a : Fq // a ≠ 0} :=
    ⟨fun a => ⟨a.1 * w, mul_ne_zero a.2 hw⟩, fun a => ⟨a.1 / w, div_ne_zero a.2 hw⟩,
      fun a => Subtype.ext (mul_div_cancel_right₀ _ hw), fun a => Subtype.ext (div_mul_cancel₀ _ hw)⟩
  rw [nonzero, Handoff.given_unif_eq, PMF.map_comp]
  exact unif_map_comp_equiv e Subtype.val

end RangeTest

open RangeTest in
/-- The range test's product is a square exactly when the bits' value is at least `q`. -/
theorem isSquare_rangeProduct (b : Fin 23 → Bool) (t : Fq) (ht : t ≠ 0) : IsSquare (rangeProduct b t) ↔ ¬ value b < q := by
  rw [rangeProduct_eq, isSquare_sq_mul ht, isSquare_factor]

open RangeTest in
/-- For a uniform nonzero coin, the law of the range test's product depends on the bits through the verdict alone. -/
theorem rangeProduct_law (b b' : Fin 23 → Bool) (h : value b < q ↔ value b' < q) :
    nonzero.map (rangeProduct b) = nonzero.map (rangeProduct b') := by
  obtain ⟨w, hw, e⟩ := exists_sq_factor (factor_ne_zero b) (factor_ne_zero b')
    (by rw [isSquare_factor, isSquare_factor, h])
  conv_lhs => rw [← nonzero_map_mul hw, PMF.map_comp]
  congr 1
  funext t
  simp only [Function.comp, rangeProduct_eq, e]
  ring

/-- **Range.** The product is a non-square exactly when the bits' value is below `q`, and its law depends on the bits
through that verdict alone. -/
theorem range_holds : Range := ⟨isSquare_rangeProduct, rangeProduct_law⟩

end GyreHelped.Ahead
