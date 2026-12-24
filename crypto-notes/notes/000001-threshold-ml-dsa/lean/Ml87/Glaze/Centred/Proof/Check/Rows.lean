import Ml87.Glaze.Centred.Statement.List
import Ml87.Glaze.Centred.Game.Proof.Figures.Derived
-- A copy of `Glaze.Centred.Proof.Check.Rows` at the constants of ML-DSA-87.
/-! # The numbers of the rows, as the key check needs them -/
noncomputable section
namespace Glaze.Game.Centred
open Common hiding Vec
open Common.KeyOnly JointTest Classical Qty
open Finset hiding image
variable {ρ : Row}

/-- Ranges that hold all rows. The reserve is at most 1/8, and at each variance an entry of size 2^21 leaves no room. -/
structure In (ρ : Row) : Prop where
  numbers : 2 ^ 14 ≤ ρ.b ∧ 2 ^ 52 ≤ ρ.fixedHalf ∧ ρ.fixedHalf < 2 ^ 58 ∧ 2 ^ 82 ≤ ρ.fixedScale ∧ ρ.fixedScale < 2 ^ 85
  scaled : 0 < ρ.D
  variances : ∀ p, 0 < (ρ.reduced p).2 ∧ 0 < (ρ.reduced p).1 ∧
    2 * ρ.fixedHalf < 60 * (2 ^ 42 * ((ρ.reduced p).2 * 2 ^ 64) / ((ρ.reduced p).1 * ρ.D ^ 2))
  reserve : 8 * (1200 ^ 2 * (ρ.reduced 2).2) ≤ (ρ.reduced 2).1 ∧ 8 * (32 * 941 ^ 2 * (ρ.reduced 0).2) ≤ (ρ.reduced 0).1
  scale : 1 ≤ ρ.scale ∧ ρ.scale ≤ ρ.fixedScale / 2 ^ 64 + 1 / 2 ^ 10
  len : 2 * ρ.fixedHalf / 2 ^ 64 - 1 / 2 ^ 54 ≤ ρ.B ^ 2

def halfOf (ρ : Row) : ℤ := let B := bAt ρ lnHi * 2 ^ 64 * 2 ^ 64 / ρ.fixedScale; (B * B + 2 ^ 63) / 2 ^ 64 / 2
theorem fine : ∀ ρ ∈ rows,
    (2 ^ 14 ≤ bAt ρ lnHi ∧ 2 ^ 52 ≤ halfOf ρ ∧ halfOf ρ < 2 ^ 58 ∧ 2 ^ 82 ≤ ρ.fixedScale ∧ ρ.fixedScale < 2 ^ 85) ∧ 0 < ρ.D ∧
    (∀ p, 0 < (ρ.reduced p).2 ∧ 0 < (ρ.reduced p).1 ∧
      2 * halfOf ρ < 60 * (2 ^ 42 * ((ρ.reduced p).2 * 2 ^ 64) / ((ρ.reduced p).1 * ρ.D ^ 2))) ∧
    (8 * (1200 ^ 2 * (ρ.reduced 2).2) ≤ (ρ.reduced 2).1 ∧ 8 * (32 * 941 ^ 2 * (ρ.reduced 0).2) ≤ (ρ.reduced 0).1) ∧
    (1 ≤ 9 ^ 6 * 6 / (ρ.m₀ * lnHi) ∧ 9 ^ 6 * 6 / (ρ.m₀ * lnLo) ≤ ρ.fixedScale / 2 ^ 64 + 1 / 2 ^ 10) ∧
    0 ≤ lenAt ρ lnLo ∧ 2 * halfOf ρ / 2 ^ 64 - 1 / 2 ^ 54 ≤ lenAt ρ lnLo ^ 2 := by decide +kernel

theorem inside (h : ρ ∈ rows) : In ρ := by
  obtain ⟨a, b, c, d, ⟨s0, s1⟩, l0, l1⟩ := fine ρ h
  have e : ρ.fixedHalf = halfOf ρ := by rw [Row.fixedHalf, b_eq h]; rfl
  have m : (0 : ℝ) < ρ.m₀ := Nat.cast_pos.2 (rows_agree ρ h).1
  have := lnLo_pos; have := log_two_pos
  have s0 := (Rat.cast_le (K := ℝ)).2 s0
  have s1 := (Rat.cast_le (K := ℝ)).2 s1
  have l1 := (Rat.cast_le (K := ℝ)).2 l1
  push_cast at s0 s1 l1
  refine ⟨by rwa [e, b_eq h], b, by rwa [e], d, ⟨s0.trans ?_, le_trans ?_ s1⟩, ?_⟩
  · rw [Row.scale]; gcongr; exact log_two_mem.2
  · rw [Row.scale]; gcongr; exact log_two_mem.1
  · rw [e]; exact l1.trans (pow_le_pow_left₀ (Rat.cast_nonneg.2 l0) (B_mem h).1 2)

theorem In.real (h : In ρ) (p) : 0 < ((ρ.reduced p).2 : ℝ) ∧ 0 < ((ρ.reduced p).1 : ℝ) := by
  exact_mod_cast And.intro (h.variances p).1 (h.variances p).2.1
/-- The deviation of a class of polynomials. -/
def sigma (ρ : Row) (p : Fin 3) : ℝ := √((if p = 0 then ρ.dev.1 else if p = 1 then ρ.devZero else ρ.dev.2) ^ 2 - 16 ^ 2)
theorem dev_eq (x κ j) : (ρ.checked x κ).dev j = sigma ρ (Row.sort j) := by fin_cases j <;> rfl
theorem sigma_sq (h : In ρ) (p) : sigma ρ p ^ 2 = (ρ.reduced p).1 / (ρ.reduced p).2 := by
  have t : (0 : ℝ) < ρ.T' := by simpa [Row.reduced] using (h.real 0).1
  have one {a : ℝ} (e : a - 16 ^ 2 = (ρ.reduced p).1 / (ρ.reduced p).2) : √(√a ^ 2 - 16 ^ 2) ^ 2 = (ρ.reduced p).1 / (ρ.reduced p).2 := by
    have := div_pos (h.real p).2 (h.real p).1
    rw [Real.sq_sqrt (by linarith : 0 ≤ a), Real.sq_sqrt (by linarith), e]
  fin_cases p
  · exact one (by simp [Row.reduced]; field_simp; ring)
  · refine one ?_
    by_cases c : ρ.dev₀ = 0 <;> simp [Row.reduced, c] <;> field_simp <;> ring
  · exact one (by simp [Row.reduced]; field_simp; ring)

end Glaze.Game.Centred
