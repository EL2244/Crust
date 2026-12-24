import Gyre.Keyed.Quantum.Proof.Top
import Gyre.Keyed.Quantum.Proof.Any
import Gyre.Keyed.Quantum.Proof.SplitZero
import Gyre.Keyed.Quantum.Proof.Conceal
import Gyre.Keyed.Quantum.Proof.ScrubTop
import Gyre.Keyed.Quantum.Proof.ScrubStep
import Gyre.Keyed.Quantum.Proof.ScrubClean
import Gyre.Keyed.Quantum.Proof.FollowAll
import Gyre.Keyed.Quantum.Proof.FollowParts
import Gyre.Keyed.Quantum.Proof.Pass
import Gyre.Keyed.Quantum.Proof.Sizes
import Gyre.Keyed.Quantum.Proof.StaysJoin
import Gyre.Late.Main
/-! # Gyre's party with typed inputs against quantum queries: the theorems -/
namespace Gyre.Keyed.Typed.Lifted.Main

theorem hides : Hides :=
  hides_of splits conceals (scrubs_of Scrub.nearStep Scrub.cleanStep) redraws (follows_of_parts step_parts)
    (passes_of Late.keeps) Late.Main.records Late.begins
theorem byRules : ByRules := byRules_of hides
theorem againstQuantum : AgainstQuantum := againstQuantum_of byRules
theorem shadowMeets : ShadowMeets := fun _ _ A _ _ _ _ => meets_shadow A
theorem tables : Tables := Lifted.tables
theorem sizes : Sizes := sizes_hold
theorem staysQuantum : StaysQuantum := Lifted.staysQuantum
theorem asks : Asks := Lifted.asks
theorem joins : Joins := Lifted.joins
theorem byCircuits : ByCircuits := byCircuits_of againstQuantum
theorem countSizes : CountSizes := Lifted.countSizes
end Gyre.Keyed.Typed.Lifted.Main
