import Proof.Common.MemFrame
import Proof.Model.X86.State
import Proof.X86.Events

/-!
# Memory that changes inside given regions: the states of x86-64

`Proof/Common/MemFrame.lean` has `agrees_outside rs m m'`, that the memory `m'` is `m` outside the
regions `rs`. This file uses it for x86-64 states: a program stays in memory when the stores miss
it.
-/

namespace FrodoAsm.X86

/-- A program that is in the memory of one state is in that of another that agrees with it
outside regions that do not overlap the program. -/
theorem holds_code_of_agrees_outside {s s' : X86State} {pc : BitVec 64}
    {l : List (BitVec 8)} {rs : List (BitVec 64 × Nat)} (h : holds_code s pc l)
    (hag : agrees_outside rs s.memory s'.memory)
    (hno : ∀ r : BitVec 64 × Nat, r ∈ rs → no_overlap (pc, l.length) r) :
    holds_code s' pc l := by
  show load_list pc l.length s'.memory = l
  rw [load_list_of_agrees_outside hag pc l.length hno]
  exact h

end FrodoAsm.X86
