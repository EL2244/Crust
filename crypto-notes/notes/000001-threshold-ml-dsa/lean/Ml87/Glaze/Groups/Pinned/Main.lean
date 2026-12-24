import Ml87.Glaze.Groups.Witness.Pinned
import Ml87.Glaze.Groups.Witness.CodeMet
/-! # Glaze, joined, on small groups: the games are pinned, and the premises on the programs can be met -/
namespace Ml87.Glaze.Groups

theorem Pinned.games : _root_.Glaze.Game.Joined.Pinned.Games := _root_.Glaze.Game.Joined.Pinned.games
theorem Pinned.reaches : _root_.Glaze.Game.Joined.Pinned.Reaches := _root_.Glaze.Game.Joined.Pinned.reaches
theorem codeMet : _root_.Glaze.Game.Joined.CodeMet := _root_.Glaze.Game.Joined.codeMet

end Ml87.Glaze.Groups
