import Proof.X86.Ibt
import Proof.X86.ReturningRun

/-!
# From the code after the landing pad to the whole routine

The statement of a whole routine follows from that of its code after the four-byte landing pad,
and a hypothesis on regions outside the code moves the same four bytes.
-/

namespace FrodoAsm.X86

open trace_event

/-! ## The statement of the whole code -/

/-- A region outside the code `mc` at `pc` is outside its code `tmc` after the landing pad, at
`pc + 4`. -/
theorem no_overlap_code_after_pad {mc tmc : List (BitVec 8)}
    (hbridge : mc = [0xf3, 0x0f, 0x1e, 0xfa] ++ tmc) {pc : Nat} {r : BitVec 64 × Nat}
    (h : no_overlap (BitVec.ofNat 64 pc, mc.length) r) :
    no_overlap (BitVec.ofNat 64 (pc + 4), tmc.length) r := by
  have hpad : ([0xf3, 0x0f, 0x1e, 0xfa] : List (BitVec 8)).length = 4 := rfl
  have hlen : mc.length = tmc.length + 4 :=
    calc mc.length = ([0xf3, 0x0f, 0x1e, 0xfa] ++ tmc).length := congrArg List.length hbridge
      _ = ([0xf3, 0x0f, 0x1e, 0xfa] : List (BitVec 8)).length + tmc.length := List.length_append
      _ = 4 + tmc.length := congrArg (· + tmc.length) hpad
      _ = tmc.length + 4 := Nat.add_comm 4 tmc.length
  rw [hlen] at h
  exact no_overlap_after_pad h

/-- `landing_pad_wrap` for a code that starts with the landing pad. `hP` is that the rest of the
precondition does not depend on the instruction pointer. -/
theorem ensures_of_noibt {mc tmc : List (BitVec 8)}
    (hbridge : mc = [0xf3, 0x0f, 0x1e, 0xfa] ++ tmc) {P Q : X86State → Prop}
    {ws : List (BitVec 64 × Nat)} (pc : Nat)
    (hP : ∀ (s : X86State) (y : BitVec 64), P s → P ({ s with RIP := y }))
    (h : calls x86 Model.X86.at_ret
      (fun s => holds_code s (BitVec.ofNat 64 (pc + 4)) tmc ∧
        s.RIP = BitVec.ofNat 64 (pc + 4) ∧ P s) Q (frame ws)) :
    calls x86 Model.X86.at_ret
      (fun s => holds_code s (BitVec.ofNat 64 pc) mc ∧
        s.RIP = BitVec.ofNat 64 pc ∧ P s) Q (frame ws) :=
  hbridge ▸ landing_pad_wrap pc tmc hP h

end FrodoAsm.X86
