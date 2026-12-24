import Gyre.Band.Records.Typed.Proof
import Gyre.Band.Records.Typed.Proof.Figures
import Gyre.Records.TypedMain
/-! # Wide masks on the party with typed inputs, many records and resharing: the theorems -/
namespace Gyre.Band.Records.Typed.Main
open Gyre.Band.Engine (good)

theorem unforgeable : Unforgeable :=
  unforgeable_of Gyre.Records.Main.provides (Gyre.Records.Typed.Main.reads good) (Gyre.Records.Main.hides good)
theorem fromHighBits : FromHighBits := fromHighBits_of unforgeable
theorem uniformExpand : UniformExpand := uniformExpand_of unforgeable
theorem uniformHighBits : UniformHighBits := uniformHighBits_of fromHighBits
theorem figures : Figures := Typed.figures
end Gyre.Band.Records.Typed.Main
