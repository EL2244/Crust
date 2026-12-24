import Moulin.Proof.Chain.GateAll
import MoulinMajority.Proof.AllKeys.ClashDefs
noncomputable section
namespace MoulinMajority.AllKeys
open Classical Shared.Games Common Moulin.Proof
open Moulin.Proof.Box (Ora X)
open Moulin.Proof.Chain (eMatrix Good)
open scoped ENNReal

theorem lazy_call_empty (z : Ora) : lazy Ora.law (call z : X z.Ans) (fun _ => none) = Ora.law z := by
  rw [call, lazy_ask_none _ rfl]
  simp only [lazy_ret, PMF.bind_pure]

theorem guard_at (ω : Omega) : lazy Ora.law (guardTest ω) (fun _ => none) true ≤ .ofReal eMatrix := by
  rw [guardTest, lazy_map, lazy_call_empty]
  refine le_trans (le_of_eq ?_) Chain.matrices
  rw [PMF.map_apply, Shared.Gauss.Numbers.chance, PMF.toOuterMeasure_apply]
  refine tsum_congr fun A => ?_
  by_cases h : ∃ cls, ¬ Good cls A <;> simp [Set.indicator, h, Ora.law]

theorem guardRare : GuardRare := by
  rw [GuardRare, guardDraw, lazy_draw, PMF.bind_apply]
  calc ∑' ω, (unif Omega) ω * lazy Ora.law (guardTest ω) (fun _ => none) true
      ≤ ∑' ω, (unif Omega) ω * ENNReal.ofReal eMatrix := ENNReal.tsum_le_tsum fun ω => by gcongr; exact guard_at ω
    _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
end MoulinMajority.AllKeys
