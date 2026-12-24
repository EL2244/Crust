import Sylvanite.Proof.Math.Passwords.LimitBlind
/-! Programs whose results all have a property. -/
namespace Sylvanite.Pw
open Final Final.Model Limit
open Sylvanite.Comp hiding pure

/-- On every path the result is in `P`. -/
abbrev Lands {Q α} {R : Q → Type} (P : α → Prop) (c : Comp Q R α) : Prop := c.Spends (fun _ _ => 0) (fun a _ => P a) 0

theorem Lands.congr {Q α β} {R : Q → Type} {f g : α → β} {c : Comp Q R α} (h : Lands (fun a => f a = g a) c) :
    f <$> c = g <$> c := by
  induction c with
  | pure a => exact congrArg Comp.pure h
  | query q k ih => exact congrArg (Comp.query q) (funext fun r => ih r (h r).2)
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun b => ih b (h b))

theorem Lands.all {Q α} {R : Q → Type} {P : α → Prop} (h : ∀ a, P a) (c : Comp Q R α) : Lands P c := by
  induction c with
  | pure a => exact h a
  | query q k ih => exact fun r => ⟨le_rfl, ih r⟩
  | sample p k ih => exact ih

end Sylvanite.Pw
