import Moulin.Proof.Engine.FormHopB
noncomputable section
namespace Moulin.Engine.Hiding
variable {G : Setup} (D : Scene G) (j : Party G)

theorem form_a : Alike (whole D j (coveredFlat)) (formA D j) := Hop.form_a D j
theorem form_b : Alike (formA D j) (formB D j) := Hop.form_b D j
end Moulin.Engine.Hiding
