import Refine.SeedEngineFirm.Proof.Crew.Calls
/-! # The claims of Statement.Crew -/
namespace Refine.SeedEngineFirm.Proof

theorem crews_holds : Crews := fun W t P => ⟨Crew.admits_spec W t P, Crew.covers_spec' W t P⟩
theorem crewed_holds : Crewed := Crew.crewed
theorem keyCalls_holds : KeyCalls := fun W =>
  ⟨Crew.key_spec, Crew.layer_spec, fun k kid h => ⟨Crew.point_spec W k kid h, Crew.layers_spec W k kid h⟩⟩
theorem keysJoined_holds : KeysJoined := Crew.keysJoined

end Refine.SeedEngineFirm.Proof
