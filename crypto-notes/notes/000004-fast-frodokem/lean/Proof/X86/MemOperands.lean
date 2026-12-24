import Proof.Model.X86.WideStep
import Proof.Common.LanesWide
import Proof.Common.LanesWideUnary
import Proof.Common.MemFrame
import Proof.Common.MemoryInside

/-!
# Memory operands of straight-line code

The memory after a store of 64 bits inside a region.
-/

namespace FrodoAsm.X86

open trace_event

/-- A store of a word inside a region leaves the memory outside the regions. -/
theorem agrees_outside_of_store {rr ws : List (BitVec 64 × Nat)} {m : Memory} {a y : BitVec 64}
    (h : trace_within [Stores a 8] rr ws) :
    agrees_outside ws m (store64 a y m) := by
  obtain ⟨range, hr, hc⟩ : ∃ range ∈ ws,
      inside (a, 8) (range.1, range.2) :=
    h.2 a 8 List.mem_cons_self
  exact agrees_outside_write (agrees_outside_refl ws m) a 8 y.toNat hr
    (in_region_of_inside hc)

end FrodoAsm.X86
