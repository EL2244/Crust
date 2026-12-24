import Graupel.Proof.IdealKeygen.LowCore
import Graupel.Proof.IdealKeygen.Strong.Plan
import Graupel.Proof.Tamper.Strong.Turn
open Common.Hop Graupel.Rejection
/-! # Graupel after the ideal key generation: the draw of Γ on the coset meets what the hops below the table use -/
noncomputable section
namespace Graupel.IdealKeygen.Strong
open Classical Function Common Graupel.Proof Graupel.Proof.Sign
open Graupel.Tamper.Strong (Turn Turning.weight_le Turning.near_le)

theorem turn : Turn drawing Drift.real where
  near d s _ _ γ' h' := by
    obtain ⟨γ, h, rfl⟩ := (PMF.mem_support_map_iff ..).1 h'
    exact Gate.moved_near d h
  forgets d s P := by
    refine le_of_eq_of_le ((Hops.Core.avg_const ..).trans ((Hops.Core.avg_map ..).trans (congrArg _ (funext fun γ => ?_))))
      (Gate.drift (E := engine.toEngine) (N := caps.tries) (bits := caps.bits) le_rfl (by decide) Tamper.Phase.rates d
        (fun i => gammaCentre s i + d.1.1 i) P)
    refine congrArg (Gamma.worth _ _ P · 0) (funext fun i => ?_)
    simp only [Gate.drifted, Pi.add_apply, Int.cast_add]
    ring
  tilt d c hc := by
    have a : |∑ i, (autocorrelation c i : ℝ) * d.1.1 i| ≤ 128 * (12 * 1) := by
      refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_card_nsmul _ _ (12 * 1) fun i _ => ?_).trans_eq (by simp))
      rw [abs_mul]; exact mul_le_mul (Turning.weight_le hc i) (d.1.2 i) (abs_nonneg _) (by norm_num)
    simp only [Drift.real, mul_add, Finset.sum_add_distrib]
    exact (abs_add_le ..).trans (add_le_add a (Turning.near_le hc d.2))
end Graupel.IdealKeygen.Strong
