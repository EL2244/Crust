import Processor.Call
/-! Forms of instruction that are not listed. No theorem on security uses them. -/
namespace Threshold.Processor.Control
open Isa
open Machine (listed)

/-- **Not listed**: vector shifts by a register, wide vector products, masks, carry chains, shuffles by a table, and floating point. -/
theorem unlisted : (∀ m ∈ [X86.VMn.psllw, .pslld, .psllq, .psrlw, .psrld, .psrlq], ∀ d r, ¬ listed { mn := .v m, ops := [.v d 128, .v r 128] }) ∧
    (∀ i : Core.Instr, listed i → i.mask = 0 ∧ (∀ m ∈ [X86.VMn.vpmuludq, .vpmulld, .vpsllvd, .vpshufb, .vmulpd, .aesenc], i.mn ≠ .v m) ∧
      (∀ m ∈ [X86.SMn.adc, .sbb, .pdep, .repStosq], i.mn ≠ .s m) ∧ ∀ r d n m, (∀ op ∈ [A64.V3.ushl, .sshl, .mla, .sqdmulh, .fmul], i.mn ≠ .a (.v3 op r d n m)) ∧
        (i.mn = .a (.v3 .mul r d n m) → r.esize = 16) ∧ ∀ op u, i.mn ≠ .a (.vlong op u r d n m)) ∧
    listed { mn := .v .pslld, ops := [.v 0 128, .imm 1] } ∧ listed { mn := .a (.v3 .mul ⟨16, 8⟩ 0 1 2) } := by
  refine ⟨fun m h d r => ?_, fun ⟨mn, ops, k, _, _, _, _, _⟩ h => ⟨?_, fun m a e => ?_, fun m a e => ?_, fun r d n m => ⟨fun op a e => ?_, fun e => ?_, fun op u e => ?_⟩⟩, rfl, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Bool.false_ne_true
  · exact beq_iff_eq.1 (Bool.and_eq_true_iff.1 h).1
  all_goals cases e; replace h := (Bool.and_eq_true_iff.1 h).2
  iterate 3 (simp only [List.mem_cons, List.not_mem_nil, or_false] at a; rcases a with rfl | rfl | rfl | rfl | a <;> first | cases h | (rcases a with rfl | rfl <;> cases h) | (cases a; cases h))
  · dsimp only at h; split at h <;> simp_all
  · cases h
/-- **An instruction that is not listed is a fault.** -/
theorem unlisted_faults (c : Call) (s : State) (i next) (h : (c.T.fetch s.mem).code s.rip = some (i, next)) (n : ¬ listed i) : c.step s = none := by
  unfold Call.step Machine.Target.step
  rw [h]
  rcases stepM c.T.fetch Machine.observer (c.junk s).reg s with _ | x
  · rfl
  · simp [guard, n, failure]

end Threshold.Processor.Control

/-- info: 'Threshold.Processor.Control.unlisted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Processor.Control.unlisted
/-- info: 'Threshold.Processor.Control.unlisted_faults' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Processor.Control.unlisted_faults
