import MoulinBinary.JoinGood
import Lang.PrintOnce
/-! Tidy from facts that the kernel evaluates. -/
namespace Threshold.Moulin.On
open Lang

def neat (p : Lang.Proc) : Bool := p.head.fine && p.head.locals.all (·.size.getD 0 ≤ 2 ^ 20) && told p.body
theorem Tidy.of {code : Entry → Lang.Proc} (h : ∀ e, neat (code e) = true)
    (hw : ∀ e, (code e).shape = true ∧ ∃ sc, (code e).body.wf (code e).head true [] [] = .ok sc) : Tidy code := by
  simp only [neat, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨fun e => ⟨Head.wf_ok (h e).1.1, fun a ha => ?_, (h e).1.2⟩, fun e => ⟨(hw e).2, (h e).2⟩⟩
  have := (hw e).1
  simp only [Lang.Proc.shape, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at this
  exact this.1.1.2 a ha

end Threshold.Moulin.On
