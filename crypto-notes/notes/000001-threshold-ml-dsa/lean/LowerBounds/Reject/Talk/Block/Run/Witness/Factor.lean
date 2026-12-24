import LowerBounds.Reject.Talk.Block.Run.Witness.Basic
import LowerBounds.Reject.Talk.Block.Witness.Retry
/-! # The factor `m` cannot be struck -/
set_option exponentiation.threshold 400
noncomputable section
namespace LowerBounds.Reject.Talk.Block.Run
open MeasureTheory Real
open LowerBounds.Reject.Gauss (Vec Weights level gain discount)
open scoped ENNReal

/-- The claim `Within` with the factor `m` struck is false. The proof takes one party with two attempts. -/
theorem m_needed : ¬ ∀ (T R n J M : ℕ) (D Ω Msg : Type) [MeasurableSpace D] [MeasurableSpace Ω] [Countable Msg]
    (P : Plain T R n J D ((Fin M → Vec R n) × Ω) Msg) (use : Fin T → Fin J → Fin M) (τ ε b₀ K κ : ℝ) (w : Fin R → ℝ),
    P.Ok → Pieces P → P.gauss.PiecesOk → 0 < τ → P.ChallengesOk τ → Weights n τ w → P.gauss.Wide τ w b₀ → 0 < ε →
    KeyFree use P ε → 0 < K → T * gain ε K < 1 → 0 ≤ κ → κ ≤ 2 → κ ≤ level K * √(discount n τ w * T) * b₀ →
    ∀ m : ℕ, within P m ≤ ENNReal.ofReal ((exp (-κ) / (1 - gain ε K)) ^ T + T * gain ε K) := fun H => by
  let c : Unit → Fin 256 → ℤ := fun _ k => if k.val < 49 then 1 else 0
  have hc : ∀ d, IsChallenge (c d) := fun _ => isChallenge_ones
  let S := setting65 1 (Measure.dirac ()) c 6.3 1.41
  have hS : S.Ok := ok_setting65 measurable_const
  have hM : Talk.Mldsa65 S := mldsa65_setting65 (by norm_num) hc
  have hμ := Gauss.moment_equal (T := 1) (data := PMF.pure ()) (c := c) (acc := fun _ _ => 0) (by norm_num) hc 250
    (y₁ := 0.611) (y₂ := 0.5009) (X₁ := 3.63) (X₂ := 6.1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 0 ()
  obtain ⟨h1, h2⟩ := retry_ok (S := S) (g := 0.82) (ε := 1 / 2 ^ 64) (s := 250) hS hM.1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hμ (Gauss.error_le (by norm_num) (by norm_num) (by norm_num))
  have hx := gain_run
  have h3 := H 1 11 256 2 2 Unit _ _ (retry S 0.82) _ 49 (1 / 2 ^ 64) 0.020277 7.9 0.15 Gauss.weight65 (ok_retry hS)
    pieces_retry hM.1 (by norm_num) (fun d _ => hM.challengesOk d 0) Gauss.weights65 hM.wide (by norm_num)
    (keyFree_of_block (ok_retry hS) h1)
    (by norm_num) (by push_cast; linarith) (by norm_num) (by norm_num)
    (by
      have hs : (0.98 : ℝ) ≤ √(discount (256 : ℕ) 49 Gauss.weight65 * (1 : ℕ)) :=
        le_sqrt_of_sq_le (le_trans (by norm_num) (mul_le_mul_of_nonneg_right Gauss.discount65 (Nat.cast_nonneg 1)))
      have hL := Gauss.level_pos (K := 7.9) (by norm_num)
      exact le_trans (b := level 7.9 * 0.98 * 0.020277) (by unfold level; norm_num) (by gcongr)) 2
  have e : within (retry S 0.82) 2 = (retry S 0.82).pass := lintegral_congr fun d => by
    congr 1; ext x; exact ⟨fun ⟨tr, k, _, h⟩ => ⟨tr, k, h⟩, fun ⟨tr, k, h⟩ => ⟨tr, k, k.isLt, h⟩⟩
  have h4 : (exp (-0.15) / (1 - gain (1 / 2 ^ 64) 7.9)) ^ 1 + ((1 : ℕ) : ℝ) * gain (1 / 2 ^ 64) 7.9 ≤ 0.9 := by
    have a : exp (-0.15 : ℝ) ≤ 1 / 1.15 := by
      rw [exp_neg, one_div]; exact inv_anti₀ (by norm_num) (by linarith [add_one_le_exp (0.15 : ℝ)])
    have b : exp (-0.15 : ℝ) / (1 - gain (1 / 2 ^ 64) 7.9) ≤ 0.88 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    push_cast; rw [pow_one]; linarith
  have h5 := h2.trans (e ▸ h3.trans (ENNReal.ofReal_le_ofReal h4))
  rw [← ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_le_ofReal_iff (by norm_num)] at h5
  norm_num at h5

end LowerBounds.Reject.Talk.Block.Run
