import Proof.X86.DecodeAppend

/-!
# The landing pad of a routine

An x86-64 routine starts with `ENDBR64`, the landing pad of an indirect branch. `landing_pad_wrap`
turns a statement of the code after the landing pad into one of the whole routine entered at the
landing pad.
-/

namespace FrodoAsm.X86

/-! ## One step over the landing pad -/

/-- The four bytes of a landing pad decode to `ENDBR64`. -/
theorem decodes_to_ENDBR64 : decodes_to [0xf3, 0x0f, 0x1e, 0xfa] ENDBR64 :=
  decodes_to_of_decode (by decide +kernel)

/-- A statement of the code `mc` entered at `pc + 4` is a statement of the landing pad and `mc`
entered at `pc`. `hP` is that `P` does not depend on the instruction pointer. -/
theorem landing_pad_wrap {P Q : X86State → Prop} {ws : List (BitVec 64 × Nat)} (pc : Nat)
    (mc : List (BitVec 8))
    (hP : ∀ (s : X86State) (y : BitVec 64), P s → P ({ s with RIP := y }))
    (h : calls x86 Model.X86.at_ret
      (fun s => holds_code s (BitVec.ofNat 64 (pc + 4)) mc ∧
        s.RIP = BitVec.ofNat 64 (pc + 4) ∧ P s) Q (frame ws)) :
    calls x86 Model.X86.at_ret
      (fun s => holds_code s (BitVec.ofNat 64 pc) ([0xf3, 0x0f, 0x1e, 0xfa] ++ mc) ∧
        s.RIP = BitVec.ofNat 64 pc ∧ P s) Q (frame ws) := by
  rintro s ⟨hcode, hip, hp⟩
  have hpc : s.RIP = BitVec.ofNat 64 pc + BitVec.ofNat 64 0 := by
    rw [hip, BitVec.add_zero]
  have hnext : BitVec.ofNat 64 pc + BitVec.ofNat 64 (0 + 4) = BitVec.ofNat 64 (pc + 4) := by
    rw [Nat.zero_add, BitVec.ofNat_add]
  -- The code after the landing pad is in memory after it.
  have hrest : holds_code s (BitVec.ofNat 64 (pc + 4)) mc := by
    rw [← hnext]
    exact ((holds_code_append s (BitVec.ofNat 64 pc) [0xf3, 0x0f, 0x1e, 0xfa] mc).1 hcode).2
  refine surely_x86_step (BitVec.ofNat 64 pc) _ 0 [0xf3, 0x0f, 0x1e, 0xfa] hcode
    (Nat.zero_le _) rfl hpc decodes_to_ENDBR64 nofun (after_unique.2 ?_)
  -- `ENDBR64` moves the instruction pointer alone, which the frame does not read.
  show returns_with x86 Model.X86.at_ret _
    { s with RIP := BitVec.ofNat 64 pc + BitVec.ofNat 64 (0 + 4) }
  rw [hnext]
  exact h { s with RIP := BitVec.ofNat 64 (pc + 4) } ⟨hrest, rfl, hP s _ hp⟩

/-! ## The hypotheses of a statement, four bytes on -/

/-- A region that does not overlap the code with its landing pad does not overlap the code
after the landing pad. -/
theorem no_overlap_after_pad {pc n : Nat} {r : BitVec 64 × Nat}
    (h : no_overlap (BitVec.ofNat 64 pc, n + 4) r) :
    no_overlap (BitVec.ofNat 64 (pc + 4), n) r := by
  intro i hi j hj heq
  refine h (4 + i) (show 4 + i < n + 4 from by have : i < n := hi; omega) j hj ?_
  rw [← heq]
  show _ + BitVec.ofNat 64 (4 + i) = BitVec.ofNat 64 (pc + 4) + _
  rw [BitVec.ofNat_add, BitVec.ofNat_add, BitVec.add_assoc]

end FrodoAsm.X86
