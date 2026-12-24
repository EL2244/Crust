import Proof.Bridge.Told
import Proof.Bridge.X86.Same

/-! # States and steps of the two models of x86-64 -/

namespace FrodoAsm.Bridge.X86

open Isa Isa.Core FrodoAsm.X86

/-- The shared model steps, whatever it takes for undefined values, and the working model has that
step. The instruction pointer of `s` is past the instruction. -/
def Sim (j : instruction) (i : Instr) : Prop :=
  ∃ μ, Instr.effect i = some μ ∧ ∀ s t u, Rel s t →
    ∃ t' e, μ.step (fun _ => 0) s.RIP u t = some (t', e) ∧
      ∃ s', x86_effect j s s' ∧ Rel s' t' ∧ s'.RIP = t'.rip ∧
        s'.events = told μ s.RIP e t'.rip ++ s.events

end FrodoAsm.Bridge.X86
