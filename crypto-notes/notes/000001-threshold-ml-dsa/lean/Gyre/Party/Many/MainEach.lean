import Gyre.Party.Many.Main
import Gyre.Party.Many.Proof.Each
/-! # Gyre's party on bytes with many records, under a cap for each process: the theorems -/
namespace Gyre.Party.Many.Each.Main

theorem seedsBy : Drawn.SeedsByEach := Seeds.Lifted.seedsByEach
theorem seeds : Drawn.SeedsEach := Seeds.seedsEach
theorem covers : Covers := Each.covers
theorem unforgeable : Unforgeable :=
  unforgeable_of Many.Main.translates Many.Main.counts Records.Typed.Givers.Main.unforgeable Band.Records.Typed.Givers.Main.unforgeable
theorem highBits : HighBits := highBits_of unforgeable
theorem toStandard : ToStandard := toStandard_of unforgeable
theorem figures : Figures := Each.figures
end Gyre.Party.Many.Each.Main
