import Glaze.Finer.Game.Closed.Numbers
/-! # Glaze at ML-DSA-65: private values from streams, and the bound in numbers -/
namespace Glaze.Finer
open _root_.Glaze

theorem Streams.fresh : _root_.Glaze.Game.Streams.Fresh := _root_.Glaze.Game.Streams.Main.fresh
theorem Streams.alike : _root_.Glaze.Game.Streams.Alike := _root_.Glaze.Game.Streams.Main.alike
theorem Streams.fed : _root_.Glaze.Game.Streams.Fed := _root_.Glaze.Game.Streams.Main.fed
theorem Streams.knownSeeds : _root_.Glaze.Game.Streams.KnownSeeds := _root_.Glaze.Game.Streams.Main.knownSeeds
theorem Streams.triesFair : _root_.Glaze.Game.Streams.TriesFair := _root_.Glaze.Game.Streams.Main.triesFair
theorem Streams.secure : _root_.Glaze.Game.Streams.Secure := _root_.Glaze.Game.Streams.Main.secure
theorem Streams.closed : _root_.Glaze.Game.Streams.Closed := _root_.Glaze.Game.Streams.Main.closed
theorem Closed.inNumbers : _root_.Glaze.Game.InNumbers := _root_.Glaze.Game.Closed.inNumbers
theorem Closed.onStreams : _root_.Glaze.Game.OnStreams := _root_.Glaze.Game.Closed.onStreams

end Glaze.Finer
