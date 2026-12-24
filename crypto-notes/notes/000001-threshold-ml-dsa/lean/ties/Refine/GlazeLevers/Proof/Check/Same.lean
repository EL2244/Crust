import Refine.GlazeLevers.Statement.Check
import Refine.GlazeLasting.Proof.Check.Test
/-! # The calls that have the text of glaze-lasting -/
namespace Refine.GlazeLevers.Check
open Aeneas Aeneas.Std Rust glaze_lasting_levers

theorem context_eq : check.context = glaze_lasting.check.context := by with_unfolding_all rfl
theorem lanes_eq (cx c n) : check.lanes cx c n = glaze_lasting.check.lanes cx c session.LANES n := by with_unfolding_all rfl
theorem powers_eq : check.powers = glaze_lasting.check.powers := by with_unfolding_all rfl
theorem joined_eq : check.joined = glaze_lasting.check.joined := by with_unfolding_all rfl
theorem lifted_eq : check.Session.call_loop1_loop0 = glaze_lasting.check.Session.call_loop0_loop0 := by with_unfolding_all rfl
theorem negated_eq : check.Session.call_loop1_loop1 = glaze_lasting.check.Session.call_loop0_loop1 := by with_unfolding_all rfl
theorem verdict_eq : check.Session.accept_loop = glaze_lasting.check.Session.accept_loop := by with_unfolding_all rfl
theorem lanes_val : session.LANES.val = 5 := by simp [session.LANES]
theorem step_val : check.STEP.val = 12 := by simp [check.STEP]

end Refine.GlazeLevers.Check
