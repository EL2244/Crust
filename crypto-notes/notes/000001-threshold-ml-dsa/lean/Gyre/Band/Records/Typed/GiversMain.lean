import Gyre.Band.Records.Typed.Proof.Givers
import Gyre.Band.Givers.Main
import Gyre.Band.Records.Typed.Main
import Gyre.Records.Main
/-! # Wide masks on the party with typed inputs, honest givers agree: the theorems -/
namespace Gyre.Band.Records.Typed.Givers.Main
open Gyre.Band.Engine (good)

theorem unforgeable : Unforgeable :=
  unforgeable_of Gyre.Records.Main.provides good (Gyre.Records.Givers.Main.hides good) Band.Givers.Main.unforgeable Typed.Main.unforgeable
theorem fromHighBits : FromHighBits := fromHighBits_of unforgeable
theorem uniformExpand : UniformExpand := uniformExpand_of unforgeable
theorem agree : Gyre.Records.Typed.Givers.Agree Band.Engine.band := fun p π _ _ _ enc enc₀ mat H E 𝒜 Q a F =>
  (Gyre.Records.Typed.Givers.flagged_le 𝒜 0 0 False).trans (by
    have := (unforgeable p π enc enc₀ mat H E 𝒜 0 0 Q a 6 F le_rfl).1
    simp only [oracle, Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_mul, zero_add] at this
    linarith)
end Gyre.Band.Records.Typed.Givers.Main
