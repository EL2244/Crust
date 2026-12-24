import MoulinHelped.Sealed.OnBytes.Proof.VeilA
import MoulinHelped.Sealed.OnBytes.Proof.VeilB
/-! # From pads to strings -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Veil
open Classical Finset Common
theorem calls_neither {Q α : Type} {R : Q → Type} {a b c : Q → Bool} (h : ∀ x, a x = false → b x = false → c x = false) (p : Prog Q R α) :
    Law.Calls a p 0 → Law.Calls b p 0 → Law.Calls c p 0 := by
  induction p with
  | ret _ => exact fun _ _ => trivial
  | draw q k ih => exact fun u v y m => ih y (u y m) (v y m)
  | ask x k ih =>
    intro u v
    have ea : a x = false := by simpa using u.1
    have eb : b x = false := by simpa using v.1
    exact ⟨by simp [h x ea eb], fun r => by simpa using ih r (by simpa using u.2 r) (by simpa using v.2 r)⟩
theorem toVeiled_of (a : StepA) (b : StepB) : ToVeiled := fun G B M _ t => by
  have nb : Law.Calls bad (B ()) 0 := calls_neither (fun x u v => by
    rcases x with _ | _ | _ | _ | _ | ⟨i, x⟩
    iterate 5 rfl
    cases x <;> first | rfl | (simp only [bad, decide_eq_false_iff_not, not_or] at u v ⊢; tauto)) _ t.sized t.narrow
  exact (a G B nb).trans (b G B M nb t.verdicts)
theorem toVeiled : ToVeiled := toVeiled_of stepA stepB
end MoulinHelped.Sealed.OnBytes.Veil
