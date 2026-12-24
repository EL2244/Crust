import GyreHelped.Statement.Ahead
/-! # Rounding: the circuit's wrap and borrow give the model's digits

Put `o = D + 1024 ϑ - q`, the offset of `D`. If `R ≥ 1024 ϑ`, then `D + R - q` lies in `[o, o + q)`, and otherwise `D + R` does.
Either way the number is `x` modulo `q`, so it is the lift `X` of `x`. Since `q ≡ 1` modulo 16, the model's digit
`(X - D - u) mod 16` is `(R - wrap - u) mod 16`, which the circuit computes from `R mod 16` with one borrow. -/
noncomputable section
namespace GyreHelped.Ahead
open Classical Finset Function Common

/-- A number in `[o, o + q)` that is `x` modulo `q` is the lift of `x`. -/
theorem lift_eq (D x : Fq) (X : ℤ) (hx : (X : Fq) = x) (h0 : offset D ≤ X) (h1 : X < offset D + q) :
    lift D x = X := by
  have e : x - (offset D : Fq) = ((X - offset D : ℤ) : Fq) := by push_cast; rw [hx]
  rw [lift, e, ZMod.val_intCast, Int.emod_eq_of_lt (by omega) (by omega)]
  ring

/-- The sum `D + R`, less `q` when `⌊R/1024⌋` reaches `ϑ`, is the lift of `D + R`. -/
theorem lift_add (D R : Fq) :
    lift D (D + R) = (D.val : ℤ) + R.val - q * (if (q - D.val + 512) / 1024 ≤ R.val / 1024 then 1 else 0 : ℕ) := by
  have hD : D.val < q := ZMod.val_lt D
  have hR : R.val < q := ZMod.val_lt R
  apply lift_eq
  · have hq : ((q : ℕ) : Fq) = 0 := ZMod.natCast_self q
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, hq, zero_mul, sub_zero,
      ZMod.natCast_zmod_val]
  · unfold offset
    simp only [q] at hD hR ⊢
    split_ifs <;> push_cast <;> omega
  · unfold offset
    simp only [q] at hD hR ⊢
    split_ifs <;> push_cast <;> omega

/-- A number in `[0, 16)` is the value of its residue modulo 16. -/
theorem cast_val_sixteen (E : ℤ) (h0 : 0 ≤ E) (h1 : E < 16) (y : ZMod 16) (hy : (E : ZMod 16) = y) :
    (E : Fq) = (y.val : Fq) := by
  have hv : (y.val : ℤ) = E := by
    rw [← hy, ZMod.val_intCast]
    exact Int.emod_eq_of_lt h0 (by simpa using h1)
  rw [← hv, Int.cast_natCast]

/-- **Rounding.** The circuit's `wrap` gives the lift of `x`, and its digits with the borrow are the model's. -/
theorem rounding_holds : Rounding := by
  intro x R u D wrap e
  have hx : x = D + R := by simp [D]
  have h1 : (D.val : ℤ) + R.val - q * wrap = lift D x := by
    rw [hx, lift_add]
  refine ⟨h1, ?_⟩
  have hu : u.val < 16 := ZMod.val_lt u
  have hw : wrap ≤ 1 := by simp only [wrap]; split_ifs <;> omega
  apply cast_val_sixteen
  · simp only [e]; split_ifs <;> omega
  · simp only [e]; split_ifs <;> omega
  · rw [← h1]
    have h16 : ((16 : ℤ) : ZMod 16) = 0 := by decide
    have hq : ((q : ℕ) : ZMod 16) = 1 := by decide
    have hr : ((R.val % 16 : ℕ) : ZMod 16) = (R.val : ZMod 16) := ZMod.natCast_mod _ 16
    simp only [e, Int.cast_add, Int.cast_mul, Int.cast_sub, h16, zero_mul, add_zero, Int.cast_natCast, hr, hq,
      ZMod.natCast_zmod_val]
    ring

end GyreHelped.Ahead
