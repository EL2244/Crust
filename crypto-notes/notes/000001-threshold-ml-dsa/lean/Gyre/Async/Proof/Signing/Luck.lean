import Gyre.Async.Proof.Arith.Base1
import Gyre.Async.Proof.Model.BasicStep
noncomputable section
namespace Gyre.Async.Base
open Gyre.Async.Arith Classical
namespace Luck
theorem calls_add {Q α : Type} {R : Q → Type} (t : Q → Bool) (p : Common.Coin.Prog Q R α) : ∀ a b, p.Calls (fun x => !t x) a →
    p.Calls t b → p.Calls (fun _ => true) (a + b) := by
  induction p with
  | ret a => exact fun _ _ _ _ => trivial
  | coin n k ih => exact fun a b h h' x => ih x a b (h x) (h' x)
  | ask x k ih =>
    intro a b h h'
    have h1 := h.1
    have h2 := h'.1
    have h3 := fun r => ih r _ _ (h.2 r) (h'.2 r)
    cases e : t x <;> simp only [e, Bool.not_false, Bool.not_true, Bool.toNat_true, Bool.toNat_false] at h1 h2 h3
    all_goals
      refine ⟨by simp only [Bool.toNat_true]; omega, fun r => ?_⟩
      convert h3 r using 1
      simp only [Bool.toNat_true]
      omega
end Luck

end Gyre.Async.Base
