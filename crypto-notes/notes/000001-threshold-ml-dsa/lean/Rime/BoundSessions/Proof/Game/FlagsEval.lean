import Rime.BoundSessions.Proof.Game.FlagsPass
import Rime.BoundSessions.Proof.Game.Sessions.FlagsEval
namespace Rime.BoundSessions.Model
export Rime.Model (Tests setting)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model

end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model.Flags

end Rime.BoundSessions.Model.Flags
noncomputable section
namespace Rime.BoundSessions.Model.Flags
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {ρ : Row} {W : World ρ.n}

theorem grows (x : Tests) (y : Model.Move ρ W) (s : Model.State ρ W) :
    Leaves (fun r => ∃ l, r.2.processes = s.processes ++ l) (Model.answer x y s) := by
  have same : ∃ l, s.processes = s.processes ++ l := ⟨[], (List.append_nil _).symm⟩
  rcases y with p | j | ⟨m, r⟩ | ⟨j, r⟩ | ⟨j, gid⟩ | ⟨m, y⟩ <;> dsimp only [Model.answer]
  · show ∃ l, _ = _; split <;> exact same
  · split
    · split
      · exact leaves_bind _ fun _ => same
      · exact same
    · exact same
  · split
    · exact leaves_bind _ fun _ => same
    · exact same
  · split
    · split
      · exact leaves_bind _ fun o => ⟨o.toList, rfl⟩
      · exact same
    · exact same
  · split
    · exact leaves_bind _ fun _ => leaves_map _ fun _ => same
    · exact same
  · split
    · exact leaves_map _ fun _ => same
    · exact same

theorem still_held (a : Held (setting ρ W)) (q : Ask (setting ρ W) (Masked.Point ρ W)) : NoDraw (a.answer (T := signer ρ W) q) := by
  cases q <;> first | exact fun _ => trivial | trivial

end Rime.BoundSessions.Model.Flags
