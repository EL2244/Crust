import Rime.BoundSessions.Proof.Game.Sessions.Spec
import Rime.Witness.HonestStatement
noncomputable section
namespace Rime.BoundSessions.Model.Honest
open Classical Finset Function Shared.Games Shared.GamesRime Common
export Rime.Witness.Honest (Kind Agreed Signed Flagged Made role)
variable {ρ : Row} {W : World ρ.n}

section
variable (g : Group (setting ρ W)) (S : SignerSet (setting ρ W))
abbrev Back (ρ : Row) (W : World ρ.n) (β : Type) := Option β × Store ρ W × List (Note (setting ρ W))
def kept (s : Store ρ W) (hd : Dig) : Masked.Values ρ := ((s.committed hd).map (·.1)).getD ⟨0, fun _ => none, 0, 0, 0⟩
def ungated (r : Fin ρ.n → Seed × (Fin ρ.n → B 80)) (j : Fin ρ.n) : Seed :=
  Masked.gated (r j).1 fun l => if l ∈ S.1.erase j then (r l).2 j else 0
end

end Rime.BoundSessions.Model.Honest
