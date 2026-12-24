import Refine.GlazeLevers.Statement.Ring
import Refine.GlazeLasting.Proof.Ring
import Refine.GlazeLasting.Proof.Slots
/-! # The calls whose text is that of glaze-lasting -/
namespace Refine.GlazeLevers.Ring
open Aeneas Aeneas.Std

theorem degree_eq : glaze_lasting_samples.params.DEGREE = glaze_lasting.params.DEGREE := by
  unfold glaze_lasting_samples.params.DEGREE glaze_lasting.params.DEGREE; rfl
theorem degree_val : glaze_lasting_samples.params.DEGREE.val = 256 := by unfold glaze_lasting_samples.params.DEGREE; rfl
theorem forward_eq : glaze_lasting_levers.ring.forward = glaze_lasting.ring.forward := by with_unfolding_all rfl
theorem backward_eq : glaze_lasting_levers.ring.backward = glaze_lasting.ring.backward := by with_unfolding_all rfl
theorem slots_eq : glaze_lasting_levers.ring.slots = glaze_lasting.ring.slots := by with_unfolding_all rfl
theorem from_slots_eq : glaze_lasting_levers.ring.from_slots = glaze_lasting.ring.from_slots := by with_unfolding_all rfl
theorem functional_eq : glaze_lasting_levers.ring.functional = glaze_lasting.ring.functional := by with_unfolding_all rfl
theorem flip_eq : glaze_lasting_levers.ring.flip = glaze_lasting.ring.flip := by with_unfolding_all rfl
end Refine.GlazeLevers.Ring
