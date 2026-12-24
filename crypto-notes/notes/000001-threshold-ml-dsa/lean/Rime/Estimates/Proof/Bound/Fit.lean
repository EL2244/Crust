import Rime.Estimates.Proof.KeyGeneration.Plan
import Rime.Estimates.Proof.Statement.Terms
noncomputable section
namespace Rime.Estimates.Bound
open Classical Finset Shared.Games Common Rime.Estimates.Keygen
theorem row_sizes : ∀ ρ ∈ rows, 0 < ρ.t ∧ ρ.t < ρ.n ∧ 1 ≤ ρ.K := by decide
theorem few {ρ : Row} (h : ρ ∈ rows) {W : World ρ.n} {C' : PieceSet (Masked.setting ρ W)} {ld} (f : Fit C' ld) : #W.C < ρ.t :=
  (card_le_card f.sub).trans_lt (by have e : #C'.1 = ρ.t - 1 := C'.2; have := (row_sizes ρ h).1; change #C'.1 < ρ.t; omega)
theorem pos_under {v : Gains} (h : Pos v) (c n) : Pos (v.under c n) := fun _ _ => h _ _
theorem pos_counted (q : ℕ) : Pos (Gains.counted q) := fun k n => by
  have e : (0 : ℝ) ≤ (k * q + n) * (k * q + n - 1) := by
    have : ((k * q + n : ℕ) : ℝ) * ((k * q + n : ℕ) - 1) ≥ 0 := by
      rcases Nat.eq_zero_or_pos (k * q + n) with z | z
      · simp [z]
      · exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (by exact_mod_cast z))
    push_cast at this; exact this
  exact ⟨fun μ hμ => ⟨le_rfl, by simp only [Gains.counted]; positivity, by simp only [Gains.counted]; positivity⟩,
    fun M => by simp only [Gains.counted]; positivity⟩
theorem pos_quantum (q d h : ℕ) : Pos (Gains.quantum q d h) := fun k n =>
  ⟨fun μ hμ => ⟨by simp only [Gains.quantum]; positivity, by simp only [Gains.quantum]; positivity, by simp only [Gains.quantum]; positivity⟩,
    fun M => by simp only [Gains.quantum]; positivity⟩
end Rime.Estimates.Bound
