import Bridge.Proof.Family
import MoulinBinary.Stmt
import Processor.Finite
/-! The game on binaries as a family of machines. This module loads no part of Mathlib. -/
namespace Bridge
open Threshold Threshold.Moulin Skel Processor

variable {ι : Type} (B : ι → Binary Entry) (code : Entry → Lang.Proc)
theorem family_binaries : Family (codeMachine code) (machine B code) :=
  fun _ => ⟨rfl, fun _ _ _ => (Whole.of_noCoin (call_events_noCoin ..)).map _⟩

end Bridge
