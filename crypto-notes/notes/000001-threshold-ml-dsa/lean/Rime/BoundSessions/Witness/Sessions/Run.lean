import Rime.BoundSessions.Witness.Sessions.KeyRun
import Rime.BoundSessions.Witness.Sessions.Sess
import Rime.Witness.Game.Run
noncomputable section
namespace Rime.BoundSessions.Model.Wit
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live
open Shared.Games.Lifted (fixed_map)
open Shared.Games.Lifted.OneH.Live (Path path_bind path_map)
open Shared.Games.Roster.Core.Wit (path_iff path_map_iff chance_pos tally_in tally_out)
open Rime.Live.Sign (chal byte msgOf)
open Rime.Live.Sign.M (F)
variable {ρ : Row} {h : Fin ρ.n}
def Act.notes {W : World ρ.n} (c : Act ρ W) (i : Fin ρ.n) : Log ρ W := c.n.map (0, i, ·)
export Rime.Witness (at' out)

end Rime.BoundSessions.Model.Wit
