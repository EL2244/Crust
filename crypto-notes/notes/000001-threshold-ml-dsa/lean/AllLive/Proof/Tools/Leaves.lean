import Common.Hops.Main
/-! # What every result of a program meets, and the support of its run on lazy tables -/
noncomputable section
namespace AllLive.Proof
open Classical Common Common.Hop
variable {Q Q' Z α β σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

theorem leaves_ret' {P : α → Prop} {a : α} (h : P a) : Leaves P (pure a : Prog Q R α) := h
theorem leaves_bind' {P : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (h : ∀ a, Leaves P (f a)) : Leaves P (p >>= f) := by
  induction p with
  | ret a => exact h a
  | draw q k ih => exact fun b => ih b
  | ask x k ih => exact fun r => ih r
theorem leaves_then {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (hp : Leaves P p)
    (h : ∀ a, P a → Leaves P' (f a)) : Leaves P' (p >>= f) := by
  induction p with
  | ret a => exact h a hp
  | draw q k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact fun r => ih r (hp r)
theorem leaves_map' {P : β → Prop} {p : Prog Q R α} (f : α → β) (h : ∀ a, P (f a)) : Leaves P (f <$> p) :=
  leaves_bind' fun a => leaves_ret' (h a)
theorem leaves_serve' {B : σ → Prop} (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (stay : ∀ x s, B s → Leaves (fun r => B r.2) (h x s))
    (p : Prog Q R α) (s : σ) (hs : B s) : Leaves (fun r => B r.2) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hs
  | draw q k ih => exact fun b => ih b s hs
  | ask x k ih => exact leaves_then (stay x s hs) fun r hr => ih r.1 r.2 hr
theorem leaves_lazyT {P : α → Prop} (ν : (z : Z) → PMF (V z)) {p : Prog Z V α} (h : Leaves P p) (T : Tab V) :
    ∀ r ∈ (lazyT ν p T).support, P r.1 := by
  induction p generalizing T with
  | ret a => intro r hr; rw [lazyT_ret, PMF.mem_support_pure_iff] at hr; subst hr; exact h
  | draw q k ih => intro r hr; rw [lazyT_draw, PMF.mem_support_bind_iff] at hr; obtain ⟨b, -, hb⟩ := hr; exact ih b (h b) T r hb
  | ask z k ih =>
    intro r hr
    cases e : T z with
    | some v => rw [lazyT_ask_some k e] at hr; exact ih v (h v) T r hr
    | none =>
      rw [lazyT_ask_none k e, PMF.mem_support_bind_iff] at hr
      obtain ⟨v, -, hv⟩ := hr; exact ih v (h v) _ r hv
end AllLive.Proof
