import Flurry.Proof.Base.Plan
import Common.MLDSA
import Common.Prog

/-! # Shared lemmas: programs that only call the hashes -/

noncomputable section
open Common
namespace Flurry
open Classical Finset Function
open scoped ENNReal

variable {α β γ : Type} {n m : ℕ}

theorem Only.bind {Q : Type} {R : Q → Type} {ok : Q → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (hp : p.Only ok)
    (hf : ∀ a, (f a).Only ok) : (p >>= f).Only ok := by
  show (p.bind f).Only ok
  induction p with
  | ret a => exact hf a
  | draw p k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact ⟨hp.1, fun r => ih r (hp.2 r)⟩
theorem Only.mono {Q : Type} {R : Q → Type} {ok ok' : Q → Prop} {p : Prog Q R α} (hp : p.Only ok)
    (h : ∀ x, ok x → ok' x) : p.Only ok' := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact ⟨h x hp.1, fun r => ih r (hp.2 r)⟩
theorem Only.map {Q : Type} {R : Q → Type} {ok : Q → Prop} {p : Prog Q R α} (f : α → β) (hp : p.Only ok) :
    (f <$> p).Only ok := Only.bind (f := fun a => Prog.ret (f a)) hp fun _ => trivial

end Flurry
