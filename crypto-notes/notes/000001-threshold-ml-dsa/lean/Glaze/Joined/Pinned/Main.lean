import Glaze.Joined.Witness.Pinned
import Glaze.Joined.Witness.PinnedEngine
/-! # The joined form of Glaze on ML-DSA-65: the games are pinned -/
namespace Glaze.Joined

theorem Pinned.games : Game.Joined.Pinned.Games := _root_.Glaze.Game.Joined.Pinned.games
theorem Pinned.reaches : Game.Joined.Pinned.Reaches := _root_.Glaze.Game.Joined.Pinned.reaches
theorem Pinned.strict : Game.Joined.Pinned.Strict := _root_.Glaze.Game.Joined.Pinned.strict
theorem Pinned.direct : Game.Joined.Pinned.Direct := _root_.Glaze.Game.Joined.Pinned.direct
theorem Pinned.hands : Game.Joined.Pinned.Hands := _root_.Glaze.Game.Joined.Pinned.hands
theorem Pinned.serves : Game.Joined.OnEngine.Pinned.Serves := _root_.Glaze.Game.Joined.OnEngine.Pinned.serves
theorem Pinned.servesWired : Game.Joined.OnEngine.Pinned.ServesWired := _root_.Glaze.Game.Joined.OnEngine.Pinned.servesWired

end Glaze.Joined
