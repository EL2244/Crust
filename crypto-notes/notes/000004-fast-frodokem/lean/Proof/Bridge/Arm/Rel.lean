import Proof.Bridge.Told
import Proof.Bridge.Arm.Same

/-! # States and steps of the two models of aarch64 -/

namespace FrodoAsm.Bridge.Arm

open Isa Isa.Core FrodoAsm.Arm

/-- The stack pointer is not a multiple of 16, and the working model allows every state. -/
def Wild (r : ArmState → ArmState → Prop) (s : ArmState) : Prop :=
  (s.registers 31).toNat % 16 ≠ 0 ∧ ∀ s', r s s'

/-- The state is `Wild`, or the shared model steps and the working model has that
step. The program counter of `s` is past the instruction. -/
def Sim (r : ArmState → ArmState → Prop) (i : Instr) : Prop :=
  ∃ μ, Instr.effect i = some μ ∧ ∀ s t u, Rel s t → Wild r s ∨
    ∃ t' e, μ.step (fun _ => 0) s.PC u t = some (t', e) ∧
      ∃ s', r s s' ∧ Rel s' t' ∧ s'.PC = t'.rip ∧
        s'.events = told μ (s.PC - 4) e t'.rip ++ s.events

/-- A class of words of the working model, and the instruction of the shared model for each word. -/
structure Pair where
  cls : Term.Class
  ins : BitVec 32 → Instr

/-- The parts that the class gives a word follow the instruction of the word. -/
def Pair.sound (p : Pair) : Prop := ∀ w n, p.cls.ins w = some n → Sim n.rel (p.ins w)

end FrodoAsm.Bridge.Arm
