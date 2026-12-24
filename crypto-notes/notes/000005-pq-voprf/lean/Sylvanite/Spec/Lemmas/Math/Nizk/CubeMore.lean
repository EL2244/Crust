import Sylvanite.Spec.Math.Nizk.Cube
/-!
`cubeSum` after all challenges, the honest `roundMsg` step to the next claim, and, under size bounds, its starting
value ⟨a, W⟩ + U₀[0] + U₁[1].
-/
open Polynomial Finset
namespace Sylvanite.Nizk

namespace TailA
variable {F K : Type} [Field F] [Field K] [Algebra F K] {m k μ : ℕ}

theorem cubeSum_full {rs : List K} (h : rs.length = μ) (a : ℕ → Fin k → K) (w : ℕ → K[X]) :
    cubeSum μ a w rs = dot (foldAll μ rs a 0) (foldAll μ rs w 0) := by
  simp [cubeSum, h]

/-- The honest message moves the true claim to the next true claim. -/
theorem chainStep_roundMsg {rs : List K} (h : rs.length < μ) (a : ℕ → Fin k → K)
    (w : ℕ → K[X]) (r : K) :
    chainStep (cubeSum μ a w rs) (roundMsg μ a w rs) r = cubeSum μ a w (rs ++ [r]) := by
  have e : 2 ^ (μ - rs.length) = 2 ^ (μ - rs.length - 1) + 2 ^ (μ - rs.length - 1) := by
    rw [← mul_two, ← pow_succ]; congr 1; omega
  simp only [cubeSum, roundMsg, chainStep, foldAll_snoc h, List.length_append,
    List.length_singleton, ← Nat.sub_sub]
  rw [e, sum_range_add]
  generalize 2 ^ (μ - rs.length - 1) = n
  simp only [fold, dot_add_left, dot_add_right, dot_sub_left, dot_sub_right, dot_smul_left,
    dot_smul_right, add_comm n, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  ring

variable (hμ : 1 ≤ μ) (hm : m + 2 * μ ≤ 2 ^ μ)
include hμ hm

/-- The sum over the whole cube is `⟨a, W⟩ + U₀[0] + U₁[1]`. -/
theorem cubeSum_nil (hk : 2 * μ ≤ k) (a : Fin m → Fin k → K) (P : Fin m → F[X]) (u₀ u₁ : K[X]) :
    cubeSum μ (tabA μ a) (tabW μ P u₀ u₁) [] =
      ∑ r, dot (a r) ((P r).map (algebraMap F K)) + u₀.coeff 0 + u₁.coeff 1 := by
  have := sum_tabW hμ hm
    (fun i => AddMonoidHom.mk' (dot (tabA μ a i)) (dot_add_right _)) P u₀ u₁
  simp only [AddMonoidHom.mk'_apply, tabA_slot hμ hm] at this
  simp only [cubeSum, foldAll_nil, List.length_nil, Nat.sub_zero, this]
  simp only [tabA, reserved_zero, reserved_top hμ]
  rw [dot_unit (by omega), dot_unit (by omega)]

end TailA
end Sylvanite.Nizk
