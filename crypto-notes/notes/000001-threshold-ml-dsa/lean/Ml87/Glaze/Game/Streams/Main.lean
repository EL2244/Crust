import Ml87.Glaze.Game.Proof.Streams.Fed
import Ml87.Glaze.Game.Proof.Streams.Fresh
import Ml87.Glaze.Game.Proof.Streams.Join
import Ml87.Glaze.Game.Proof.Streams.Tries
import Ml87.Glaze.Game.Witness.Streams
-- A copy of `Glaze.Game.Streams.Main` at the constants of ML-DSA-87.
/-! # Glaze with its private values read from streams: the theorems -/
namespace Glaze.Game.Streams.Main

theorem fresh : Fresh := Streams.fresh
theorem alike : Alike := Streams.alike
theorem fed : Fed := Streams.fed
theorem knownSeeds : KnownSeeds := Streams.knownSeeds
theorem triesFair : TriesFair := Streams.triesFair
theorem secure : Secure := secure_of fresh
theorem closed : Closed := closed_of fresh

end Glaze.Game.Streams.Main
