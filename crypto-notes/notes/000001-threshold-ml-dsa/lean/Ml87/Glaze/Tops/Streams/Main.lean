import Ml87.Glaze.Game.Closed.Numbers
/-! # Glaze at ML-DSA-87: private values from streams, and the bound in numbers -/
namespace Ml87.Glaze
open _root_.Glaze

theorem Streams.fresh : Game.Streams.Fresh := Game.Streams.Main.fresh
theorem Streams.alike : Game.Streams.Alike := Game.Streams.Main.alike
theorem Streams.fed : Game.Streams.Fed := Game.Streams.Main.fed
theorem Streams.knownSeeds : Game.Streams.KnownSeeds := Game.Streams.Main.knownSeeds
theorem Streams.triesFair : Game.Streams.TriesFair := Game.Streams.Main.triesFair
theorem Streams.secure : Game.Streams.Secure := Game.Streams.Main.secure
theorem Streams.closed : Game.Streams.Closed := Game.Streams.Main.closed
theorem Closed.inNumbers : Game.InNumbers := Game.Closed.inNumbers
theorem Closed.onStreams : Game.OnStreams := Game.Closed.onStreams

end Ml87.Glaze
