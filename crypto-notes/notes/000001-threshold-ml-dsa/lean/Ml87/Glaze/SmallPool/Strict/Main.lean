import Ml87.Glaze.Joined.Witness.PinnedStrict
/-! # Glaze on a pool of squares: the stricter win and the dealer's hand-out are pinned -/
namespace Ml87.Glaze.SmallPool

theorem Pinned.strict : _root_.Glaze.Game.Joined.Pinned.Strict := _root_.Glaze.Game.Joined.Pinned.strict
theorem Pinned.direct : _root_.Glaze.Game.Joined.Pinned.Direct := _root_.Glaze.Game.Joined.Pinned.direct
theorem Pinned.hands : _root_.Glaze.Game.Joined.Pinned.Hands := _root_.Glaze.Game.Joined.Pinned.hands

end Ml87.Glaze.SmallPool
