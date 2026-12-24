import Gyre.Party.Many.Proof.All
import Gyre.Party.Many.Proof.Figures
import Gyre.Party.Many.Proof.Join
import Gyre.Party.Many.Proof.More
import Gyre.Party.Many.Proof.SeedAll
import Gyre.Records.TypedGiversMain
import Gyre.Band.Records.Typed.GiversMain
/-! # Gyre's party on bytes, with many records and resharing: the theorems -/
namespace Gyre.Party.Many.Main

theorem seedsBy : Drawn.SeedsBy := Seeds.Lifted.seedsBy
theorem seeds : Drawn.Seeds := Seeds.seeds
theorem translates : ∀ wide, Translates wide := Many.translates
theorem counts : ∀ wide, Counts wide := Many.counts
theorem unforgeable : Unforgeable :=
  unforgeable_of seeds translates counts Records.Typed.Givers.Main.unforgeable Band.Records.Typed.Givers.Main.unforgeable
theorem small : Small := Many.small
theorem figures : Figures := Many.figures
theorem oneToOne : OneToOne := ⟨fun _ _ _ _ _ _ _ => Many.oneToOne, enc_injective⟩
theorem asks : Asks := Many.asks
theorem highBits : HighBits := highBits_of unforgeable
theorem toStandard : ToStandard := toStandard_of unforgeable
end Gyre.Party.Many.Main
