import Common.OracleGames.Proof.Chains
import Rime.Mldsa87.Proof.ToolSpec
noncomputable section
namespace Rime.Kit
open Common

theorem le_sq_of_near {P P' x e : ℝ} (h : Near P P' x e) : P ≤ (√(P' + e) + x) ^ 2 := by
  rcases le_total P 0 with l | l
  · exact l.trans (sq_nonneg _)
  · exact chains.2.2.2 _ _ _ _ l h
theorem hops : Hops := by
  intro P P' x e h
  have top := le_sq_of_near h
  refine ⟨fun pos => ⟨fun y hy => ?_, fun one hx => ?_⟩, fun P₀ c hc l => ?_⟩
  · have s := Real.sq_sqrt pos
    have k : 2 * √(P' + e) * x ≤ y * √(P' + e) ^ 2 + 1 / y * x ^ 2 := by
      have : 0 ≤ (y * √(P' + e) - x) ^ 2 / y := by positivity
      have e : (y * √(P' + e) - x) ^ 2 / y = y * √(P' + e) ^ 2 - 2 * √(P' + e) * x + 1 / y * x ^ 2 := by field_simp; ring
      linarith
    rw [s] at k
    nlinarith
  · rcases le_total (P' + e) 1 with l | l
    · have s := Real.sq_sqrt pos
      have r : √(P' + e) ≤ 1 := Real.sqrt_le_one.2 l
      nlinarith
    · nlinarith [sq_nonneg x]
  · unfold Near at *
    rw [← mul_add, Real.sqrt_mul hc, ← mul_add]
    exact (Real.sqrt_le_sqrt l).trans ((Real.sqrt_mul hc P).trans_le (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg c)))
end Rime.Kit
