import Refine.Frazil.Proof.Tables.Values.Scripts
/-! # The verdict bit of the model -/
namespace Refine.Frazil.Tables.Proof

theorem joined_holds : Joined := ⟨fun _ _ _ _ => Iff.rfl, fun _ _ _ _ => Iff.rfl⟩

end Refine.Frazil.Tables.Proof
