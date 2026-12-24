import Refine.Gyre.MainRaw
import Refine.Gyre.Proof.Each
import Gyre.Party.Many.MainEach
/-! # The bounds on the code with many records, under a cap for each process -/
namespace Refine.Gyre.Each.Main
theorem unforgeable : Unforgeable := unforgeable_of _root_.Gyre.Party.Many.Each.Main.unforgeable
theorem highBits : HighBits := highBits_of _root_.Gyre.Party.Many.Each.Main.highBits
theorem standard : ToStandard := toStandard_of Refine.Gyre.Main.expands _root_.Gyre.Party.Many.Each.Main.unforgeable
theorem rawSpread : RawSpread := Each.rawSpread
theorem rawStandard : RawStandard := fun w p κ K X enc₀ 𝒜 wide NG N Q a F G n pre R s x h =>
  (Raw.Main.reads ..).trans_le (standard w p κ K X enc₀ (Raw.plain 𝒜) wide NG N Q a F G n pre R s x h).1
end Refine.Gyre.Each.Main
