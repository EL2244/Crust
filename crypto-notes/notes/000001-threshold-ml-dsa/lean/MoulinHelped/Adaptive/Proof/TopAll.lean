import MoulinHelped.Adaptive.Proof.TopCallsAll
import MoulinHelped.Adaptive.Proof.TopClashFalls
import MoulinHelped.Adaptive.Proof.TopKey
import MoulinHelped.Adaptive.Proof.TopShape
import MoulinHelped.Adaptive.Proof.TopSim
/-! # The claims from the steps -/
open MoulinMajority
namespace MoulinHelped.Adaptive
set_option exponentiation.threshold 400
theorem figure_holds : Figure := fun G fit => ⟨sets_le fit, by
  have s : (G.sets : ℝ) ≤ 2 ^ 127 := by exact_mod_cast sets_le fit
  unfold fallError
  refine add_le_add ?_ le_rfl
  rw [mul_div_assoc, div_eq_mul_one_div (G.maxRuns : ℝ)]
  exact mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right s (by positivity)).trans (by norm_num)) (Nat.cast_nonneg _)⟩
/-- All bounds follow from the simulation. -/
theorem bounds_of : FromSimulation := fun sim =>
  ⟨unforgeable_of sim profilesFalls clashesFalls, quantum_of' sim profilesFalls clashesFalls, secret_of sim profilesFalls clashesFalls,
    secretQuantum_of sim profilesFalls clashesFalls, fromStock_of sim profilesFalls clashesFalls, fromLattices_of sim profilesFalls clashesFalls⟩
theorem oracles_hold : OraclesPassed := fun _ _ _ _ _ => rfl
end MoulinHelped.Adaptive
