import Ml87.Glaze.Common.Hops.Proof.Basic
-- A part of `Common.Hops.Proof.Basic` that the copy in `Ml87/Glaze/Common` leaves out, with no constant changed.
/-! # Values of programs -/
namespace Common.Hop
variable {Q α β : Type} {R : Q → Type}

theorem leaves_bind {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (hp : Leaves P p)
    (hf : ∀ a, P a → Leaves P' (f a)) : Leaves P' (p >>= f) := by
  induction p with
  | ret a => exact hf a hp
  | draw p k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun r => ih r (hp r)
theorem leaves_true (p : Prog Q R α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_map {P : β → Prop} (p : Prog Q R α) {f : α → β} (hf : ∀ a, P (f a)) : Leaves P (f <$> p) :=
  leaves_bind (leaves_true p) fun a _ => hf a

end Common.Hop
