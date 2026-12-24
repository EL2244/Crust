import Rime.BoundSessions.Witness.Base.Key
import Rime.Witness.Game.KeyRun
namespace Rime.BoundSessions.Live
export Rime.Live (group0 honest mem_honest rowToy)
end Rime.BoundSessions.Live
namespace Rime.BoundSessions.Model.Wit
export Rime.Witness (Gt Wt group0 honest mem_honest)
end Rime.BoundSessions.Model.Wit
noncomputable section
namespace Rime.BoundSessions.Model.Wit
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Live
open Shared.Games.Lifted.OneH.Live (Path)
open Shared.Games.Roster.Core.Wit (path_iff)
variable {ρ : Row} (C : Finset (Fin ρ.n)) (h : Fin ρ.n) (F : Prf)
def stage (a : Fin ρ.n → Option (Run (Gt C h F))) : List (Fin ρ.n × Option (Run (Gt C h F))) := (honest C).map fun i => (i, a i)
def procs0 : List (Group (Gt C h F) × Held (Gt C h F)) := (honest C).map fun i => (group0 C h F, held0 C h F i)
variable {C h F}
theorem proc0 {i : Fin ρ.n} (hi : i ∉ C) : (procs0 C h F)[(honest C).idxOf i]? = some (group0 C h F, held0 C h F i) := by
  simp [procs0, List.getElem?_idxOf (mem_honest.2 hi)]
end Rime.BoundSessions.Model.Wit
