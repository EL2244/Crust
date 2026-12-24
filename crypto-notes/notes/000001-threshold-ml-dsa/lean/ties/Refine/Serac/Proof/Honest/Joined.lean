import Refine.Serac.Proof.Honest.Rebuilt
import Refine.Serac.Proof.Honest.Open
import Refine.Serac.Proof.Honest.Release
import Refine.Serac.Proof.Honest.Sums
/-! # The pads cancel -/
noncomputable section
namespace Refine.Serac.Proof.Honest
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Classical

theorem cancels : Cancels := fun g S sh layer h d =>
  let s := sums_cancel g S sh layer h d
  ⟨s.1, s.2.1, s.2.2.1, s.2.2.2, fun κ kit nonce c D β u x o k pool sums nonceSums hS he =>
    open_cancels h d κ kit nonce c D β u x o k pool sums nonceSums hS he⟩

end Refine.Serac.Proof.Honest
