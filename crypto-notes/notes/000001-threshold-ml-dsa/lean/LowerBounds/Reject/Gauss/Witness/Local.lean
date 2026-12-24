import LowerBounds.Reject.Gauss.Witness.Mldsa
import LowerBounds.Reject.Gauss.Main
/-! # The hypotheses on local tests can be met

A key-free proof under free inputs covers honest play, so the local cut meets every hypothesis of `AttemptsLocal`. -/
noncomputable section
namespace LowerBounds.Reject.Gauss
open MeasureTheory ProbabilityTheory Common
open scoped ENNReal

theorem Model.KeyFree.checked {T R n : ℕ} {D : Type} {M : Model T R n D} {ε : ℝ} (h : M.KeyFree ε) : M.KeyFreeChecked ε := by
  intro j
  have hp : ∀ i, IsProbabilityMeasure (M.stateDist i) := fun i => by
    unfold Model.stateDist Model.keyDist Model.pieceDist; infer_instance
  obtain ⟨G, hG, hb⟩ := h j (fun _ => honest) (fun i d => ⟨MeasurableSet.univ, by
    have := hp i
    simp [honest]⟩) rfl
  exact ⟨G, hG, by simpa [Model.passHonest] using hb⟩

theorem local65_local {D : Type} (T : ℕ) (data : PMF D) (c : D → Fin 256 → ℤ) {g : ℝ} (hg : 0 ≤ g) : (local65 T data c g).Local :=
  ⟨fun j d s => min 1 (g * (equal65 T data c 6.3 1.41 fun _ _ => 0).ratio j d s),
    fun j d => ⟨measurable_const.min (measurable_const.mul (Model.measurable_ratio _ j d)),
      fun s => ⟨le_min zero_le_one (mul_nonneg hg (Model.ratio_nonneg _ j d s)), min_le_left _ _⟩⟩, fun _ _ => rfl⟩

/-- At 17 parties a local test meets the hypotheses and passes between once in 1,950,000 and once in 60,000 attempts. -/
theorem witness_local {D : Type} (data : PMF D) (c : D → Fin 256 → ℤ) (hc : ∀ d, IsChallenge (c d)) :
    ∃ M : Model 17 11 256 D, Mldsa65 M ∧ M.Local ∧ M.KeyFreeChecked (1 / 2 ^ 64) ∧
      1 / ((1950000 : ℕ) : ℝ≥0∞) ≤ M.passHonest ∧ M.passHonest ≤ 1 / 60000 := by
  obtain ⟨-, -, h1, h2, h3⟩ := witness data c hc
  have hl := local65_local 17 data c (g := 0.4267) (by norm_num)
  exact ⟨_, h1, hl, h2.checked, h3, (attemptsLocal D).2.2 _ h1 hl h2.checked⟩

end LowerBounds.Reject.Gauss
