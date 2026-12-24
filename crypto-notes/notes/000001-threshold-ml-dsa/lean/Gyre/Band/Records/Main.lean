import Gyre.Band.Records.Proof
import Gyre.Records.Main
/-! # Wide masks on real links, with many records and resharing: the theorems -/
namespace Gyre.Band.Records.Main

theorem unforgeable : Unforgeable := unforgeable_of (Gyre.Records.Main.hides Engine.good)
theorem fromHighBits : FromHighBits := fromHighBits_of unforgeable
theorem toStandard : ToStandard := toStandard_of unforgeable
theorem uniformExpand : UniformExpand := uniformExpand_of unforgeable
theorem atRandom : AtRandom := atRandom_of fromHighBits
theorem atRandomOuter : AtRandomOuter := atRandomOuter_of fromHighBits
theorem atRandomSigned : AtRandomSigned := atRandomSigned_of fromHighBits
theorem keeps : Gyre.Records.KeepsKey Engine.band := Gyre.Records.keepsKey_of Engine.good Reshare.Main.keeps
end Gyre.Band.Records.Main
