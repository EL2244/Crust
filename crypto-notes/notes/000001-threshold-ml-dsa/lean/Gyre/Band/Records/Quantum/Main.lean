import Gyre.Band.Records.Quantum.Stays
import Gyre.Records.Quantum.Main
/-! # Wide masks on the typed party with many records, against quantum queries: the theorems -/
namespace Gyre.Band.Records.Lifted.Main
open Gyre.Records.Typed.Lifted (splits conceals scrubs_of redraws follows)
open Gyre.Records.Typed.Lifted.Scrub (nearStep cleanStep)
open Gyre.Records.Late (keeps routes step_holds hooks ends blanks)

theorem byRules : ByRules := byRules_of splits conceals (scrubs_of nearStep cleanStep) redraws follows keeps routes step_holds hooks ends blanks
theorem againstQuantum : AgainstQuantum := againstQuantum_of byRules
theorem wider : Wider := Gyre.Records.Typed.Givers.wider _
theorem agree : Gyre.Records.Typed.Lifted.GiversAgree Band.Engine.band := fun p π _ _ enc mat H E 𝒜 a e₁ x e₂ e₃ F z₁ zx z₂ z₃ m =>
  (Gyre.Records.Typed.Givers.flagged_le 𝒜 0 0 False).trans (by simpa [Below] using (byRules p π enc mat H E 𝒜 0 0 6 a e₁ x e₂ e₃ F le_rfl z₁ zx z₂ z₃ m).1)
theorem fromHighBits : FromHighBits := fromHighBits_of byRules
theorem uniformExpand : UniformExpand := uniformExpand_of byRules
theorem total : Total := total_of againstQuantum
theorem staysQuantum : StaysQuantum := Lifted.staysQuantum
theorem asks : Asks := Lifted.asks
theorem joins : Joins := Lifted.joins
theorem joinsHigh : JoinsHigh := joinsHigh_of fromHighBits
end Gyre.Band.Records.Lifted.Main
