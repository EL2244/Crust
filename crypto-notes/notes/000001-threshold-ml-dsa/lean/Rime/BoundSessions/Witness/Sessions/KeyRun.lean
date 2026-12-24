import Rime.BoundSessions.Witness.Sessions.Key
import Rime.Witness.Game.KeyRun
noncomputable section
namespace Rime.BoundSessions.Model.Wit
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live
open Shared.Games.Lifted.OneH.Live (Path)
open Shared.Games.Roster.Core.Wit (path_iff)
variable {ρ : Row} (h : Fin ρ.n)
export Rime.Witness (honest vk0 stage procs0 mem_honest proc0)
abbrev empty {W : World ρ.n} : Store ρ W := .empty
end Rime.BoundSessions.Model.Wit
