import LargeRobust.Proof.Wire.Board.Thin

/-! # The step on the board -/
noncomputable section
namespace LargeRobust.Wire
open Common Board
open scoped ENNReal
open MoulinCores (costs_iff)

theorem stepBoard : StepBoard := by
  intro p W _ R C C' D g u ok fair calls
  have c : MoulinCores.Costs (cost p.N) D (g + (p.N + 1) * u) := ((costs_iff.2 calls.1).add ((costs_iff.2 calls.2).times (p.N + 1))).mono (fun x => by cases x <;> simp [cost]) le_rfl
  refine (pads_le fair).trans ((swap_le fair).trans (add_le_add_right ((thin_le ok fair).trans ((rare (M := {}) (S := {}) fair c
    ⟨.first, by simp, nofun, nofun, by simp, by simp, by simp, nofun⟩ (fun _ n => (n rfl).elim) []).trans ?_)) _))
  rw [risk, List.map_nil, List.sum_nil, zero_add, div_eq_mul_inv]
  gcongr
  exact_mod_cast (by nlinarith : g + (p.N + 1) * u ≤ 2 * g + (p.N + 2) * u)

end LargeRobust.Wire
