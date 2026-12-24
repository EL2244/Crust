import Glaze.Centred.Streams.Proof.Fresh.Fresh
import Glaze.Centred.Streams.Proof.Fresh.Fed
import Glaze.Centred.Streams.Proof.Names.Top
import Glaze.Centred.Streams.Proof.Join
import Glaze.Centred.Streams.Witness.Known
/-! # The centred row on streams: the theorems -/
namespace Glaze.Game.Streams.Named

theorem fresh : Fresh := Streams.fresh
theorem alike : Alike := Streams.alike
theorem fed : Fed := Streams.fed
theorem knownSeeds : KnownSeeds := Streams.knownSeeds
theorem namesOn : NamesOn := Streams.namesOn
theorem secure : Secure₈ := secure_of fresh namesOn

end Glaze.Game.Streams.Named
