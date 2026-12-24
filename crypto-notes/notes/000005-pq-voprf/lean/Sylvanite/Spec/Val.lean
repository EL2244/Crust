import Sylvanite.Spec.Oracle
import Sylvanite.Spec.Lemmas.Eqns.Spec.Oracle
/-! The value of a coin-free program under a fixed function. -/
namespace Sylvanite.Comp
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {α β : Type}

/-- The result of a run that tosses no coin; `none` if the run reaches a coin toss. -/
def val (H : ∀ q, R q) : Comp Q R α → Option α
  | pure a => some a
  | query q k => (k (H q)).val H
  | sample _ _ => none

@[simp] theorem val_pure (H : ∀ q, R q) (a : α) : (Pure.pure a : Comp Q R α).val H = some a := rfl
@[simp] theorem val_pure' (H : ∀ q, R q) (a : α) : (Comp.pure a : Comp Q R α).val H = some a := rfl
@[simp] theorem val_ask (H : ∀ q, R q) (q : Q) : (ask q).val H = some (H q) := rfl

theorem val_bind' (H : ∀ q, R q) (c : Comp Q R α) (f : α → Comp Q R β) :
    (c.bind f).val H = (c.val H).bind fun a => (f a).val H := by
  induction c with
  | pure a => rfl
  | query q k ih => exact ih _
  | sample p k _ => rfl

@[simp] theorem val_bind (H : ∀ q, R q) (c : Comp Q R α) (f : α → Comp Q R β) :
    (c >>= f).val H = (c.val H).bind fun a => (f a).val H := val_bind' H c f

@[simp] theorem val_map (H : ∀ q, R q) (c : Comp Q R α) (f : α → β) :
    (f <$> c).val H = (c.val H).map f := by
  show (c.bind _).val H = _
  rw [val_bind']; cases c.val H <;> rfl

/-- Substituting programs whose values are `H`. -/
theorem val_subst (H' : ∀ q, R' q) (H : ∀ q, R q) (h : ∀ q, Comp Q' R' (R q))
    (e : ∀ q, (h q).val H' = some (H q)) (c : Comp Q R α) : (c.subst h).val H' = c.val H := by
  induction c with
  | pure a => rfl
  | query q k ih => rw [subst, val_bind', e]; exact ih _
  | sample p k _ => rfl

theorem eval_of_val {H : ∀ q, R q} {c : Comp Q R α} {a : α} (h : c.val H = some a) :
    c.eval H = PMF.pure a := by
  induction c with
  | pure b => cases h; rfl
  | query q k ih => exact ih _ h
  | sample p k _ => cases h

end Sylvanite.Comp
