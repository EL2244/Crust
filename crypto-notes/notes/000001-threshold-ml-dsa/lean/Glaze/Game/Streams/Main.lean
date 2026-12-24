import Glaze.Game.Proof.Streams.Fed
import Glaze.Game.Proof.Streams.Fresh
import Glaze.Game.Proof.Streams.Join
import Glaze.Game.Proof.Streams.Tries
import Glaze.Game.Witness.Streams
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
