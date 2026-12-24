import Graupel.Keygen.Program.Witness.Lives
import Graupel.Keygen.Program.Proof.Fits
/-! # Consistent accounts exist -/
noncomputable section
namespace Graupel.Keygen.Program.Witness
open MoulinUnaided.Engine.Witness (past_of reaches)

theorem accounts : Accounts := fun G t hG ht sub => by
  obtain ⟨a, u, out, rfl, h1, h2, h3, h4, h5, -⟩ := past_of reaches 0 hG ht (fits G t) (plain sub) ⟨_, fun D g x _ _ => lives t D g x⟩
  exact ⟨a.t.to.toList.map (·, a.points u, a.last.g), a, u, out, rfl, h1, h2, h3, h4, h5, fun ρ hρ =>
    ⟨_, List.mem_map.2 ⟨ρ, Option.mem_toList.2 hρ, rfl⟩, rfl, fun _ _ => rfl⟩⟩
end Graupel.Keygen.Program.Witness
