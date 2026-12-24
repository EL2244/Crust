import Block.Engine.Proof.FormHopB
noncomputable section
namespace MoulinBlock.Engine.Hiding
variable {G : Setup} (D : Scene G) (j : Party G)

theorem form_a : Alike (whole D j (coveredFlat)) (formA D j) := Hop.form_a D j
theorem form_b : Alike (formA D j) (formB D j) := Hop.form_b D j
end MoulinBlock.Engine.Hiding
