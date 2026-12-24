import Proof.Model.Arm.Call

/-! # Stepping the aarch64 model up to the return -/

namespace FrodoAsm.Arm

/-- The steps before the return. -/
abbrev arm_body : ArmState → ArmState → Prop := body arm Model.Arm.at_ret

/-- One step of a program in memory, not its return. -/
theorem surely_body_step {Q : ArmState → Prop} {s : ArmState} (pc : BitVec 64)
    (ws : List (BitVec 32)) (i : Nat) (w : BitVec 32)
    {instr : ArmState → ArmState → Prop} (hw : ws[i]? = some w) (hn : w ≠ 0xd65f03c0#32)
    (hcode : aligned_holds_code s pc (bytes_of_words ws))
    (hpc : s.PC = pc + BitVec.ofNat 64 (4 * i)) (hdec : decode w = some instr)
    (h : after (instr ({ s with PC := (pc + BitVec.ofNat 64 (4 * (i + 1))) })) (surely arm_body Q)) :
    surely arm_body Q s := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hw
  have hb := holds_code_word s pc ws i hi hcode.2
  rw [← hpc] at hb
  have hr : ¬ Model.Arm.at_ret s := fun hr => hn (holds_code_word_unique hb hr)
  refine .later ?_ fun s' hs' => h.2 s' ((arm_iff_of_holds_code hi hcode hpc hdec s').1 hs'.2)
  obtain ⟨s', hs'⟩ := h.1
  exact ⟨s', hr, (arm_iff_of_holds_code hi hcode hpc hdec s').2 hs'⟩

/-- The return of a program in memory. -/
theorem returns_with_step {Q : ArmState → Prop} {s : ArmState} (pc : BitVec 64)
    (ws : List (BitVec 32)) (i : Nat) {instr : ArmState → ArmState → Prop}
    (hw : ws[i]? = some 0xd65f03c0#32) (hcode : aligned_holds_code s pc (bytes_of_words ws))
    (hpc : s.PC = pc + BitVec.ofNat 64 (4 * i)) (hdec : decode 0xd65f03c0#32 = some instr)
    (h : after (instr ({ s with PC := (pc + BitVec.ofNat 64 (4 * (i + 1))) })) Q) :
    returns_with arm Model.Arm.at_ret Q s := by
  obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.mp hw
  have hb := holds_code_word s pc ws i hi hcode.2
  rw [e, ← hpc] at hb
  refine .now ⟨hb, ?_⟩
  rwa [funext fun s' => propext (arm_iff_of_holds_code hi hcode hpc (e ▸ hdec) s')]

end FrodoAsm.Arm
