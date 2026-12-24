import Proof.Model.Call

/-!
# Segments of a run that say what the run computes

`value_run_segment` states what a run computes: its first condition is of the general registers,
the vector registers and the memory, and its last condition is a relation of the first state to
the state that the run leaves. The zero flag is not carried across a cut, so a cut of a
routine is at a point where it is not live. The form suits a straight routine, where each
segment relates the state it leaves to one first state.
-/

namespace FrodoAsm.X86

/-- `value_run_segment code pc rs slot ret P R ip ip' evs`: from a state at `ip` with `code` at
`pc`, `P` of its registers and memory, and `ret` in the eight bytes at `slot`, the run returns to a
state at `ip'` that `R` relates to the first one. That state keeps the callee-saved registers and
the mask registers, changes memory only in `rs`, and adds the events `evs`. -/
def value_run_segment (code : List (BitVec 8)) (pc : Nat) (rs : List (BitVec 64 × Nat))
    (slot ret : BitVec 64)
    (P : (BitVec 4 → BitVec 64) → (BitVec 5 → BitVec 512) → Memory → Prop)
    (R : (BitVec 5 → BitVec 512) → Memory → (BitVec 4 → BitVec 64) → (BitVec 5 → BitVec 512) →
      Memory → Prop)
    (ip ip' : BitVec 64) (evs : List trace_event) : Prop :=
  ∀ (Q : X86State → Prop) (regs : BitVec 4 → BitVec 64) (simd : BitVec 5 → BitVec 512)
    (masks : BitVec 3 → BitVec 64) (fl : Bool) (mem : Memory) (ev : List trace_event),
    holds_code ⟨ip, regs, simd, masks, fl, mem, ev⟩ (BitVec.ofNat 64 pc) code →
    P regs simd mem →
    load64 slot mem = ret →
    (∀ (regs1 : BitVec 4 → BitVec 64) (simd1 : BitVec 5 → BitVec 512) (fl1 : Bool)
        (mem1 : Memory),
      R simd mem regs1 simd1 mem1 →
      (∀ i : BitVec 4, i = 3 ∨ i = 5 ∨ 12 ≤ i.toNat → regs1 i = regs i) →
      agrees_outside rs mem mem1 →
      Q ⟨ip', regs1, simd1, masks, fl1, mem1, evs ++ ev⟩) →
    returns_with x86 Model.X86.at_ret Q ⟨ip, regs, simd, masks, fl, mem, ev⟩

end FrodoAsm.X86
