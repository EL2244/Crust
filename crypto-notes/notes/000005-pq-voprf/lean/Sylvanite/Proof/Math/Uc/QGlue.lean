import Sylvanite.Proof.Math.Uc.QDefs
import Sylvanite.Proof.Math.Quantum.Rt
/-! From one-sided bounds on all events to an advantage. -/
open ENNReal
namespace Sylvanite.Final.Uc.Wrap
open Quantum

theorem amp_le {p e d : ℝ≥0∞} (hp : p ≤ 1) : (rt (p + e) + d) ^ 2 ≤ p + (e + 2 * (1 + rt e) * d + d ^ 2) := by
  have h1 : rt (p + e) ≤ 1 + rt e := (rt_add_le p e).trans (by
    gcongr; simpa [rt] using rt_mono hp)
  calc (rt (p + e) + d) ^ 2 = rt (p + e) ^ 2 + 2 * rt (p + e) * d + d ^ 2 := by ring
    _ ≤ (p + e) + 2 * (1 + rt e) * d + d ^ 2 := by rw [rt_sq]; gcongr
    _ = _ := by ring

theorem adv_le_of_le {p p' : PMF Bool} {ε : ℝ≥0∞} (h : ∀ E, Pr p E ≤ Pr p' E + ε) : adv p p' ≤ ε := by
  have t := h (· = true)
  have f := h (· = false)
  have one : ∀ r : PMF Bool, r true + r false = 1 := fun r => by simpa using r.tsum_coe
  have pf : ∀ r : PMF Bool, Pr r (· = false) = r false := fun r => by
    simp [Pr]
  rw [pr_true_eq, pr_true_eq] at t
  rw [pf, pf] at f
  refine sup_le (tsub_le_iff_left.2 t) (tsub_le_iff_left.2 ?_)
  refine ENNReal.le_of_add_le_add_right (p'.apply_ne_top false) ?_
  calc p' true + p' false = p true + p false := (one p').trans (one p).symm
    _ ≤ p true + (p' false + ε) := by gcongr
    _ = _ := by ring

end Sylvanite.Final.Uc.Wrap
