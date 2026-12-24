import MoulinBinary.ControlX64A
import MoulinBinary.ControlX64B
import MoulinBinary.ControlX64C
import MoulinBinary.ControlA64
import MoulinBinary.ControlMeets
/-! Controls of the statements on single calls. Times, Leaves and Passes speak of two ready calls, on the secrets 0 and 1; Meets, Fails and Refused
speak of statements on all ready calls. No theorem on security uses them. -/
namespace Threshold.Processor.Control

namespace Twin
/-- **The compiled small program meets the statements**, on both processors. The two calls are ready for it. -/
theorem holds : (Meets X.binary prog ∧ Passes X.binary) ∧ Meets A.binary prog ∧ Passes A.binary := ⟨⟨X.holds, X.passes⟩, A.holds, A.passes⟩
/-- **With a branch on the secret in the place of the conditional move, it fails them.** The two calls still commit as the program does and end swept. -/
theorem branch_fails : (Times X.branch ∧ Fails X.branch prog) ∧ Times A.branch ∧ Fails A.branch prog := ⟨X.branch_fails, A.branch_fails⟩
/-- **So it does with one wipe less**: of the workspace, of a register or of the end of the stack at the return, where the two calls differ only in
what they leave, or of a register before the commit. -/
theorem wipe_fails : (∀ B ∈ [X.work, X.reg, X.stack, A.work, A.reg, A.stack], Leaves B ∧ Fails B prog) ∧ ∀ B ∈ [X.out, A.out], Times B ∧ Fails B prog := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨⟨X.work_fails, X.reg_fails, X.stack_fails, A.work_fails, A.reg_fails, A.stack_fails⟩, X.out_fails, A.out_fails⟩
end Twin

/-! More kinds of flaws, in binaries written by hand. These clear only some free registers and not the workspace, so that other calls tell against them
also without the flaw. Here only the two calls single out the flaw. -/

/-- **A binary whose time depends on a secret is refused.** On the two calls each gives the marks of its program other than calls of hash
functions and ends swept, yet shows different events. The branches in the code of a hash function and on an open flag are for x86-64 only. -/
theorem timed_refused : (∀ b ∈ X.timed, Times Machine.x64 b 0 ∧ Refused Machine.x64 b 0) ∧
    (∀ b ∈ A.timed, Times Machine.a64 b 0 ∧ Refused Machine.a64 b 0) ∧
    Times Machine.x64 (X.hashing (X.test ++ [0x74, 0x00])) 2 ∧ Refused Machine.x64 (X.hashing (X.test ++ [0x74, 0x00])) 2 :=
  ⟨fun b h => ⟨X.timed_differ b h, refused _ _ _ (X.timed_differ b h).1⟩, fun b h => ⟨A.timed_differ b h, refused _ _ _ (A.timed_differ b h).1⟩,
    X.hash_differs, refused _ _ _ X.hash_differs.1⟩
/-- **So is one that leaves a secret behind**, at the return, or on x86-64 in a register at a call out. On the two calls each gives the marks
of its program, yet shows different events. -/
theorem left_refused : (∀ b ∈ X.left, Leaves Machine.x64 b 0 ∧ Refused Machine.x64 b 0) ∧
    (∀ b ∈ A.left, Leaves Machine.a64 b 0 ∧ Refused Machine.a64 b 0) ∧
    Leaves Machine.x64 (X.code X.reply) 1 ∧ Refused Machine.x64 (X.code X.reply) 1 :=
  ⟨fun b h => ⟨X.left_differ b h, refused _ _ _ (X.left_differ b h)⟩, fun b h => ⟨A.left_differ b h, refused _ _ _ (A.left_differ b h)⟩,
    X.out_differs.1, refused _ _ _ X.out_differs.1⟩
/-- **Without the flaw, the two calls show the same events** and end swept: no operation and a conditional move on both processors, a clean call
out and a hash function with no branch on x86-64. This is about the two calls only: it does not say that these binaries meet the six statements. -/
theorem twins_pass : (Passes Machine.x64 (X.code []) 0 ∧ Passes Machine.x64 (X.code (X.test ++ [0x48, 0x0F, 0x44, 0xC1])) 0 ∧
    Passes Machine.x64 (X.code ([0x33, 0xC0] ++ X.reply)) 1 ∧ Passes Machine.x64 (X.hashing []) 2) ∧
    Passes Machine.a64 (A.code []) 0 ∧ Passes Machine.a64 (A.code [0xF100013F, 0x9A8A0129]) 0 :=
  ⟨⟨X.clean0, X.clean1, X.clean2, X.clean3⟩, A.clean0, A.clean1⟩

end Threshold.Processor.Control

/-- info: 'Threshold.Processor.Control.Twin.holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Processor.Control.Twin.holds
/-- info: 'Threshold.Processor.Control.Twin.branch_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Processor.Control.Twin.branch_fails
/-- info: 'Threshold.Processor.Control.Twin.wipe_fails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Processor.Control.Twin.wipe_fails
/-- info: 'Threshold.Processor.Control.timed_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Processor.Control.timed_refused
/-- info: 'Threshold.Processor.Control.left_refused' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Processor.Control.left_refused
/-- info: 'Threshold.Processor.Control.twins_pass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Processor.Control.twins_pass
/-- info: 'Threshold.Processor.Control.X.stuck_fault' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Processor.Control.X.stuck_fault
