import Solution
import Witness.ArmSites
import Witness.ContractClaims
import Witness.StackClaims
import Witness.Verus
import Witness.X86Leaks

/-!
# The safety of a call under a contract

A call that is `ready` holds its frame as the `_STACK` claim of its routine says. `tools/Frames.lean`
checks that the two claims have one size of frame. The samplers pass the test `contracted`, which
routines that leak or read too far fail.
-/

namespace FrodoAsm.Witness

open FrodoAsm.Verus Caller

theorem held_of_meets {v p ret mc k tables c args pc sp ra s} (hv : Serves v p)
    (h : meets v mc k tables c args) (held : frame_held v ret mc k) (call : Call p mc args pc sp ra s)
    (hr : ready c tables [(pc, mc.length), (sp, v.pop)] (c.writes ++ [(sp - N k, k)]) s.mem) :
    StackClaims.Held p (pc + N (mc.length - ret.length)) ra sp (sp - N k) s :=
  let ⟨_, safe⟩ := (h pc sp ra _ hr).2
  StackClaims.held hv held call ((returns_of_safe hv safe call).imp within_self fun _ _ q => q.2)
    fun w hw => hr.2.2.2 w hw _ List.mem_cons_self

theorem zeros_required [Unspecified] (x table) : (sample ⟨x, 128⟩ table).requires fun _ => 0 := by
  have : u8.view ⟨table, 24⟩ (fun _ => 0) = List.replicate 24 0 := rfl
  simp only [sample, sample.requires, Seq.len, u8.length_view, this]
  exact ⟨by decide, by decide, forall_range (n := 12).mpr (by kernel_decide)⟩

theorem x86_sample_contracted [Unspecified] : X86Leaks.contracted X86.frodo_sample_mc :=
  ⟨_, _, rfl, rfl, zeros_required _ _, Solution.X86.FRODO_SAMPLE_SUBROUTINE_CONTRACT ⟨_, 128⟩ _⟩

theorem arm_sample_contracted [Unspecified] : ArmRefused.contracted (Arm.entry Arm.frodo_sample_mc) :=
  ⟨_, _, rfl, rfl, zeros_required _ _, Solution.Arm.FRODO_SAMPLE_SUBROUTINE_CONTRACT ⟨_, 128⟩ _⟩

end FrodoAsm.Witness
