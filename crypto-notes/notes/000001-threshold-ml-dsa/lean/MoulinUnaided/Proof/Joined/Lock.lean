import MoulinUnaided.Proof.Joined.Plan
import Common.Tools.Prog
/-! # Rules for programs in lockstep -/
noncomputable section
namespace MoulinUnaided.Joined
open Common
variable {O α β α' β' : Type} {RO : O → Type}

namespace Lock
theorem bind {r : α → β → Prop} {r' : α' → β' → Prop} {p : Prog O RO α} {p' : Prog O RO β} {k : α → Prog O RO α'}
    {k' : β → Prog O RO β'} (h : Lock r p p') (hk : ∀ a b, r a b → Lock r' (k a) (k' b)) : Lock r' (p >>= k) (p' >>= k') := by
  induction h with
  | ret h => exact hk _ _ h
  | draw p _ ih => exact .draw p ih
  | ask x _ ih => exact .ask x ih
theorem map {r : α → β → Prop} {r' : α' → β' → Prop} {p : Prog O RO α} {p' : Prog O RO β} {f : α → α'} {f' : β → β'}
    (h : Lock r p p') (hf : ∀ a b, r a b → r' (f a) (f' b)) : Lock r' (f <$> p) (f' <$> p') :=
  h.bind fun a b e => .ret (hf a b e)
theorem mono {r r' : α → β → Prop} {p : Prog O RO α} {p' : Prog O RO β} (h : Lock r p p') (hr : ∀ a b, r a b → r' a b) :
    Lock r' p p' := by
  induction h with
  | ret h => exact .ret (hr _ _ h)
  | draw p _ ih => exact .draw p ih
  | ask x _ ih => exact .ask x ih
theorem refl (p : Prog O RO α) : Lock Eq p p := by
  induction p with
  | ret a => exact .ret rfl
  | draw p _ ih => exact .draw p ih
  | ask x _ ih => exact .ask x ih
end Lock
end MoulinUnaided.Joined
