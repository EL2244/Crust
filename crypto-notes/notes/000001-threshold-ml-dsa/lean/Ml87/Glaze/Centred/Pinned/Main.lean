import Ml87.Glaze.Centred.Witness.PinnedKeys
-- A copy of `Glaze.Centred.Pinned.Main` at the constants of ML-DSA-87.
/-! # The centred row: the games are pinned, the theorems -/
namespace Ml87.Glaze.Centred

theorem Dealt.pinned : _root_.Glaze.Game.Dealt.Pinned.Games := _root_.Glaze.Game.Dealt.Pinned.games
theorem Dealt.pinnedMessages : _root_.Glaze.Game.Dealt.Pinned.OnMessages := _root_.Glaze.Game.Dealt.Pinned.onMessages
theorem Keys.pinned : _root_.Glaze.Game.Generated.Pinned.OverCoins := _root_.Glaze.Game.Generated.Pinned.overCoins
theorem Keys.pinnedMessages : _root_.Glaze.Game.Generated.Pinned.Messages := _root_.Glaze.Game.Generated.Pinned.messages
theorem Keys.stores : _root_.Glaze.Game.Generated.Pinned.Stores := _root_.Glaze.Game.Generated.Pinned.stores

end Ml87.Glaze.Centred
