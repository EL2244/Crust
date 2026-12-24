import Graupel.Keygen.Links.Main
import Graupel.Keygen.Links.Proof.Cut.Top
import Graupel.Keygen.Links.Proof.Split
import Graupel.Keygen.Links.Proof.JoinTop
import Graupel.Keygen.Links.Proof.RunsOn
import Graupel.Keygen.Links.Proof.Tracks
/-! # Graupel's key generation on real messages in all rounds: the theorems -/
namespace Graupel.Keygen.Links.Joined.Main
theorem cut_compiles : Cut.Compiles := Cut.compiles
theorem cut_moves : Cut.SameMoves := Cut.sameMoves
theorem runs_on : RunsOn := runsOn
theorem tracks : Tracks := Links.tracks
theorem to_engine : ToEngine := toEngine Main.keys splits cut_compiles
theorem counts : Counts := Links.counts cut_moves Main.guess_costs Main.costs
theorem secure : Secure := Links.secure to_engine Main.guess Main.on_random cut_moves Main.guess_costs Main.costs
theorem from_standard : FromStandard := fromStandard to_engine Main.guess Main.on_random cut_moves Main.guess_costs Main.costs
end Graupel.Keygen.Links.Joined.Main
