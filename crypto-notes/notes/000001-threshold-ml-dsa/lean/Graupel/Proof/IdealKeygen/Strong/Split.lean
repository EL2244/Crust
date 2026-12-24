import Graupel.Proof.IdealKeygen.Strong.Plan
import Graupel.Proof.Tamper.Strong.Split
open Common.Hop
/-! # Graupel after the ideal key generation: two signatures at one point solve MSIS, and otherwise the list is packed -/
noncomputable section
namespace Graupel.IdealKeygen.Strong
open Common Common.Threshold
open Graupel.Tamper.Strong.Front (Fits Kept kept_release split_le)
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
theorem fits (test) : Fits (course F T N C test) (Strong.hash F T N) := by
  refine ⟨fun _ => rfl, fun _ => rfl, fun y s => ?_, fun g pk x s h r hr => ?_⟩
  · simp only [Strong.hash, course, call, Prog.serve, IdealKeygen.answer, Tamper.Release.answer, Tamper.answer, Sum.elim_inl,
      Move.isOracle, or_true, if_true]
    rfl
  rcases x with x | c <;> simp only [course, IdealKeygen.answer] at hr <;> split_ifs at hr
  · obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 (fixed_map .. ▸ hr)
    exact kept_release F T N C g test pk x s.2 h y hy
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact h
  · obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact h
  · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 (fixed_map .. ▸ hr)
    exact ⟨h.1, rfl, h.2.2⟩
theorem split : Split := fun _ F T N C n A => split_le C n (fits F T N C _) A
end Graupel.IdealKeygen.Strong
