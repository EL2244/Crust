import Proof.Arm.Abi
import Proof.Common.MemFrame

/-!
# Memory that changes inside given regions: the states of aarch64

`agrees_outside rs m m'` of `Proof/Common/MemFrame.lean` is that the memory `m'` is `m` outside the
regions `rs`. Here: a program outside the regions is still in memory.
-/

namespace FrodoAsm.Arm

/-- A program that is in one memory is in another that agrees with it outside regions that do
not overlap the program. -/
theorem aligned_holds_code_of_agrees_outside {s s' : ArmState} {pc : BitVec 64}
    {l : List (BitVec 8)} {rs : List (BitVec 64 × Nat)} (h : aligned_holds_code s pc l)
    (hag : agrees_outside rs s.memory s'.memory)
    (hno : ∀ r, r ∈ rs → no_overlap (pc, l.length) r) : aligned_holds_code s' pc l := by
  exact ⟨h.1, (load_list_of_agrees_outside hag pc l.length hno).trans h.2⟩

/-- The program `ws` is in the memory `m` at `pc`, which is a multiple of four. It is
`aligned_holds_code` of any state whose memory is `m`. -/
def program_at (m : Memory) (pc : BitVec 64) (ws : List (BitVec 32)) : Prop :=
  aligned_holds_code ⟨pc, fun _ => 0, fun _ => 0, false, m, []⟩ pc (bytes_of_words ws)

/-- The program is in a memory that agrees, outside regions that do not overlap the program,
with one that it is in. -/
theorem program_at_of_agrees_outside {m m' : Memory} {pc : BitVec 64} {ws : List (BitVec 32)}
    {rs : List (BitVec 64 × Nat)} (h : program_at m pc ws) (hag : agrees_outside rs m m')
    (hno : ∀ r, r ∈ rs → no_overlap (pc, (bytes_of_words ws).length) r) :
    program_at m' pc ws :=
  aligned_holds_code_of_agrees_outside
    (s' := ⟨pc, fun _ => 0, fun _ => 0, false, m', []⟩) h hag hno

/-- A program that is loaded in a state is in the memory of the state. -/
theorem program_at_of_loaded {s : ArmState} {pc : BitVec 64} {ws : List (BitVec 32)}
    (h : aligned_holds_code s pc (bytes_of_words ws)) : program_at s.memory pc ws :=
  h

end FrodoAsm.Arm
