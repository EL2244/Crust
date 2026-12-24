import Gyre.Records.Quantum.Proof.Top
import Gyre.Records.Quantum.Proof.SplitZero
import Gyre.Records.Quantum.Proof.Conceal
import Gyre.Records.Quantum.Proof.ScrubTop
import Gyre.Records.Quantum.Proof.ScrubStep
import Gyre.Records.Quantum.Proof.ScrubClean
import Gyre.Records.Quantum.Proof.RedrawTop
import Gyre.Records.Quantum.Proof.FollowAll
import Gyre.Records.Quantum.Proof.Pass
import Gyre.Records.Quantum.Proof.Sizes
import Gyre.Records.Quantum.Proof.StaysJoin
import Gyre.Records.Late.Main
import Gyre.Records.Proof.TypedGiversTop
/-! # Gyre's party with typed inputs, many records and resharing, against quantum queries: the theorems -/
namespace Gyre.Records.Typed.Lifted.Main

theorem hides : Hides :=
  hides_of splits conceals (scrubs_of Scrub.nearStep Scrub.cleanStep) redraws follows (passes_of Late.keeps) Late.Main.records Late.begins
theorem byRules : ByRules := byRules_of hides
theorem againstQuantum : AgainstQuantum := againstQuantum_of byRules
theorem shadowMeets : ShadowMeets := fun _ _ A _ _ _ _ => meets_shadow A
theorem wider : Wider := Givers.wider _
theorem agree : GiversAgree Engine.gyre := fun p π _ _ enc mat H E 𝒜 a e₁ x e₂ e₃ F z₁ zx z₂ z₃ m =>
  (Givers.flagged_le 𝒜 0 0 False).trans (by simpa [Below] using byRules p π enc mat H E 𝒜 0 0 6 a e₁ x e₂ e₃ F le_rfl z₁ zx z₂ z₃ m)
theorem tables : Tables := Lifted.tables
theorem lawful : Lawful := Lifted.lawful
theorem priced : Priced := Lifted.priced
theorem total : Total := total_of againstQuantum
theorem large : Large := Lifted.large
theorem middle : Middle := Lifted.middle
theorem staysQuantum : StaysQuantum := Lifted.staysQuantum
theorem asks : Asks := Lifted.asks
theorem joins : Joins := Lifted.joins
theorem byCircuits : ByCircuits := byCircuits_of againstQuantum
theorem countSizes : CountSizes := Lifted.countSizes
end Gyre.Records.Typed.Lifted.Main
