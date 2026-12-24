import Ml87.Glaze.Common.Smoothing.Proof.Dual
-- A copy of `Common.Smoothing.Proof.DualLattice`, cut to what is used here, with no constant changed.
/-! # Two facts on residues divided by q -/
namespace Common.Smoothing
open Real Finset Matrix MeasureTheory

set_option linter.unusedSectionVars false
variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

theorem Qr_ne : (q : ℝ) ≠ 0 := by norm_num [q]

theorem val_div_add_inj {t t' : Fq} {k k' : ℤ} (h : (t.val : ℝ) / q + k = (t'.val : ℝ) / q + k') :
    t = t' ∧ k = k' := by
  have h1 : (t.val : ℝ) + q * k = t'.val + q * k' := by
    have := Qr_ne
    field_simp at h
    linarith
  have h2 : (t.val : ℤ) + q * k = t'.val + q * k' := by exact_mod_cast h1
  have h3 : t = t' := by
    have := congrArg (Int.cast : ℤ → Fq) h2
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, add_zero,
      ZMod.natCast_zmod_val] using this
  subst h3
  exact ⟨rfl, mul_left_cancel₀ lift_Q_pos.ne' (add_left_cancel h2)⟩

end Common.Smoothing
