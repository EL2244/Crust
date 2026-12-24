import Glaze.Centred.Witness.PinnedKeys
/-! # The centred row: the games are pinned, the theorems -/
namespace Glaze.Centred

theorem Dealt.pinned : _root_.Glaze.Game.Dealt.Pinned.Games := _root_.Glaze.Game.Dealt.Pinned.games
theorem Dealt.pinnedMessages : _root_.Glaze.Game.Dealt.Pinned.OnMessages := _root_.Glaze.Game.Dealt.Pinned.onMessages
theorem Keys.pinned : _root_.Glaze.Game.Generated.Pinned.OverCoins := _root_.Glaze.Game.Generated.Pinned.overCoins
theorem Keys.pinnedMessages : _root_.Glaze.Game.Generated.Pinned.Messages := _root_.Glaze.Game.Generated.Pinned.messages
theorem Keys.stores : _root_.Glaze.Game.Generated.Pinned.Stores := _root_.Glaze.Game.Generated.Pinned.stores

end Glaze.Centred
