import Proof.Model.X86.Decode
import Proof.Model.X86.State

/-!
# The step of an x86-64 processor

An instruction of `wide_class` does what `wide_step` computes. Of the three others,
`ENDBR64` changes nothing, and `RET` and `JCC` jump and log their events; `RET` also pops a word.
-/

namespace FrodoAsm.X86

open trace_event

/-- The zero flag `z` is the value `o` where that is known. -/
def zf_holds (o : Option Bool) (z : Bool) : Prop := ∀ b : Bool, o = some b → z = b

/-- The state `s` has the instruction pointer `ip`, the mask registers `masks` and the fields
of `v`. Its zero flag has any value where `v` does not know it. -/
def wide_after (ip : BitVec 64) (masks : BitVec 3 → BitVec 64) (v : wide_state) (s : X86State) :
    Prop :=
  ∃ z : Bool, s = ⟨ip, v.regs, v.zmm, masks, z, v.mem, v.ev⟩ ∧ zf_holds v.zf z

/-- The condition holds of the zero flag. -/
def condition.holds : condition → Bool → Bool
  | IfZero, z => z
  | IfNotZero, z => !z

/-- Where a jump goes from the state `s`, whose instruction pointer is past the jump. -/
def jump_target (c : condition) (o : operand) (s : X86State) : BitVec 64 :=
  if c.holds s.zf then s.RIP + gpr_source s.registers s.memory o else s.RIP

/-- The instruction `i` leads from `s`, whose instruction pointer is past it, to `s'`. -/
def x86_effect (i : instruction) (s s' : X86State) : Prop :=
  match i with
  | ENDBR64 => s' = s
  | RET =>
    s' = { s with
      RIP := load64 (s.registers 4#4) s.memory
      registers := upd s.registers 4#4 (s.registers 4#4 + 8)
      events := Jumps s.RIP (load64 (s.registers 4#4) s.memory) ::
        Loads (s.registers 4#4) 8 :: s.events }
  | JCC c o =>
    s' = { s with RIP := jump_target c o s, events := Jumps s.RIP (jump_target c o s) :: s.events }
  | i =>
    wide_class i = true ∧
      wide_after s.RIP s.opmasks
        (wide_step i ⟨s.registers, s.vregs, some s.zf, s.memory, s.events⟩) s'

/-- One step: the bytes at the instruction pointer are an instruction, which is carried out. -/
def x86 (s s' : X86State) : Prop :=
  ∃ (l : List (BitVec 8)) (i : instruction), holds_code s s.RIP l ∧ decode l = some (i, []) ∧
    x86_effect i { s with RIP := s.RIP + BitVec.ofNat 64 l.length } s'

end FrodoAsm.X86
