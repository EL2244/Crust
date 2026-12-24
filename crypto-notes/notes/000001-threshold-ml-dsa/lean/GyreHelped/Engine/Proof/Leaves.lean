import GyreHelped.Engine.Proof.Steps
/-! # What every result of a program meets

Small tools on `Leaves`: a possible result meets what every result meets, and `Leaves` through `pure`, binds, maps, `via` and
`serve`. -/
noncomputable section
namespace GyreHelped.Engine
open Common

section Leaves
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {α β σ : Type}

theorem leaves_pure {P : α → Prop} (a : α) (h : P a) : Leaves P (pure a : Prog Q R α) := h
theorem leaves_bind {P : β → Prop} {p : Prog Q R α} {k : α → Prog Q R β} (h : Leaves (fun a => Leaves P (k a)) p) :
    Leaves P (p >>= k) := by
  induction p with
  | ret a => exact h
  | draw d f ih => exact fun b => ih b (h b)
  | ask x f ih => exact fun v => ih v (h v)
theorem leaves_mono {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (hP : ∀ a, P a → P' a) : Leaves P' p := by
  induction p with
  | ret a => exact hP a h
  | draw d f ih => exact fun b => ih b (h b)
  | ask x f ih => exact fun v => ih v (h v)
theorem leaves_all {P : α → Prop} (p : Prog Q R α) (h : ∀ a, P a) : Leaves P p := by
  induction p with
  | ret a => exact h a
  | draw d f ih => exact fun b => ih b
  | ask x f ih => exact fun v => ih v
theorem leaves_bind_all {P : β → Prop} (p : Prog Q R α) {k : α → Prog Q R β} (h : ∀ a, Leaves P (k a)) :
    Leaves P (p >>= k) := leaves_bind (leaves_all p h)
theorem leaves_map {P : β → Prop} (f : α → β) {p : Prog Q R α} (h : Leaves (fun a => P (f a)) p) : Leaves P (f <$> p) := by
  induction p with
  | ret a => exact h
  | draw d k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun v => ih v (h v)
theorem leaves_via {P : α → Prop} {p : Prog Q R α} (hp : Leaves P p) (h : (x : Q) → Prog Q' R' (R x)) :
    Leaves P (p.via h) := by
  induction p with
  | ret a => exact hp
  | draw d f ih => exact fun b => ih b (hp b)
  | ask x f ih => exact leaves_bind_all (h x) fun r => ih r (hp r)
/-- A result that the program can give meets what every result meets. -/
theorem Leaves.of_possible {P : α → Prop} {p : Prog Q R α} {a : α} (h : Leaves P p) (hn : ¬ Leaves (· ≠ a) p) : P a := by
  induction p with
  | ret b => exact (not_not.1 hn) ▸ h
  | draw d f ih => exact let ⟨b, hb⟩ := not_forall.1 hn; ih b (h b) hb
  | ask x f ih => exact let ⟨v, hv⟩ := not_forall.1 hn; ih v (h v) hv
/-- A property of the host's state that each answer keeps holds when the program ends. -/
theorem leaves_serve (H : (x : Q) → σ → Prog Q' R' (R x × σ)) (I : σ → Prop)
    (hH : ∀ x s, I s → Leaves (fun r => I r.2) (H x s)) (p : Prog Q R α) (s : σ) (hs : I s) :
    Leaves (fun r => I r.2) (p.serve H s) := by
  induction p generalizing s with
  | ret a => exact hs
  | draw d f ih => exact fun b => ih b s hs
  | ask x f ih => exact leaves_bind (leaves_mono (hH x s hs) fun r hr => ih r.1 r.2 hr)
end Leaves
end GyreHelped.Engine
