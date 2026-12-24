import Ml87.Glaze.Groups.Witness.Strict
import Ml87.Glaze.Groups.Witness.PinnedEngine
/-! # Glaze, joined, on small groups: the stricter win, the dealer and the engine are pinned -/
namespace Ml87.Glaze.Groups

theorem Pinned.strict : _root_.Glaze.Game.Joined.Pinned.Strict := _root_.Glaze.Game.Joined.Pinned.strict
theorem Pinned.direct : _root_.Glaze.Game.Joined.Pinned.Direct := _root_.Glaze.Game.Joined.Pinned.direct
theorem Pinned.hands : _root_.Glaze.Game.Joined.Pinned.Hands := _root_.Glaze.Game.Joined.Pinned.hands
theorem Pinned.handsDirect : _root_.Glaze.Game.Joined.Pinned.HandsDirect := _root_.Glaze.Game.Joined.Pinned.handsDirect
theorem Pinned.serves : _root_.Glaze.Game.Joined.OnEngine.Pinned.Serves := _root_.Glaze.Game.Joined.OnEngine.Pinned.serves
theorem Pinned.servesWired : _root_.Glaze.Game.Joined.OnEngine.Pinned.ServesWired := _root_.Glaze.Game.Joined.OnEngine.Pinned.servesWired

end Ml87.Glaze.Groups
