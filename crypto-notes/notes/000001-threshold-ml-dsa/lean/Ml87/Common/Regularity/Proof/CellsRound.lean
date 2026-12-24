import Ml87.Common.Regularity.Proof.Span
-- A copy of `Common.Regularity.Proof.CellsRound` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Power2Round: the high and low parts of a vector -/
noncomputable section
namespace Common.Regularity
open Classical

/-- Power2Round: `t = 2^d t₁ + t₀`. -/
theorem scaleUp_add_low (t : Vec 8 Fq) : scaleUp (high t) + modq (low t) = t := by
  funext k
  have hx : ((t k).val : ℤ) < 8380417 := by exact_mod_cast ZMod.val_lt (t k)
  have h0 : (0 : ℤ) ≤ (t k).val := Int.natCast_nonneg _
  have e : (((high t k).val : ℕ) : ℤ) * 8192 + modpm (t k).val 8192 = (t k).val := by
    simp only [high_form, Fin.val_ofNat]
    unfold modpm
    split_ifs <;> omega
  have e' := congrArg (Int.cast : ℤ → Fq) e
  push_cast at e'
  rw [ZMod.natCast_zmod_val] at e'
  simp only [Pi.add_apply, scaleUp, modq, low_form]
  linear_combination e'

theorem abs_low_le (t : Vec 8 Fq) (k) : |low t k| ≤ 4096 := by
  (rewrite [low_fun]; beta_reduce; unfold modpm)
  split_ifs <;> (rw [abs_le]; omega)

end Common.Regularity
