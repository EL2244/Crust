import Moulin.Proof.Engine.FormHop
import MoulinUnaided.Carries.Proof.Engine.FormHopB
noncomputable section
namespace Moulin.Engine.Hiding
variable {G : Setup} (D : Scene G) (j : Party G)

theorem form_aC : Alike (whole D j (coveredFlatC)) (formAC D j) := Hop.form_aC D j
theorem form_bC : Alike (formAC D j) (formBC D j) := Hop.form_bC D j
end Moulin.Engine.Hiding
