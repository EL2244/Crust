import Gyre.Keyed.Quantum.Proof.Lazy
import Gyre.Keyed.Proof.Walk
/-! # Couplings that hold until a bad event on the left

Two runs stay coupled, with equal answers and related states, until the left one reaches a bad state, which its host never
leaves. From then on the runs may part: a bad state on the left loses in the end. -/
noncomputable section
namespace Gyre.Keyed.Typed.Lifted
open Common Classical Function
open scoped ENNReal
variable {Q α β σ τ : Type} {R : Q → Type}

/-- Every value that `p` can give is related to every value. -/
theorem Coupled.of_left {Rel : α → β → Prop} {p : PMF α} (p' : PMF β) (h : ∀ a ∈ p.support, ∀ b, Rel a b) :
    Coupled Rel 1 0 p p' := fun F F' _ hF => by
  rw [one_mul, add_zero]
  calc mean p F ≤ mean p fun _ => mean p' F' := mean_mono p fun a ha =>
        calc F a = mean p' fun _ => F a := (mean_const _ _).symm
          _ ≤ mean p' F' := mean_mono p' fun b _ => hF a b (h a ha b)
    _ = mean p' F' := mean_const _ _
variable {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Rel : σ → τ → Prop} {Bad : σ → Prop}
theorem coupled_bad (stay : ∀ x s, Bad s → ∀ r ∈ (h x s).support, Bad r.2) (c : Prog Q R α) {s : σ} (t : τ) (hs : Bad s)
    (c' : Prog Q R α) {P : α × σ → α × τ → Prop} :
    Coupled (fun r r' => P r r' ∨ Bad r.2) 1 0 (lawWith h c s) (lawWith h' c' t) :=
  Coupled.of_left _ fun a ha _ => .inr (lawWith_inv stay c hs a ha)
/-- Two hosts that stay coupled until a bad event on the left, which the left host keeps. -/
theorem coupled_till_bad
    (hh : ∀ x s t, Rel s t → Coupled (fun r r' => (r.1 = r'.1 ∧ Rel r.2 r'.2) ∨ Bad r.2) 1 0 (h x s) (h' x t))
    (stay : ∀ x s, Bad s → ∀ r ∈ (h x s).support, Bad r.2) (c : Prog Q R α) {s : σ} {t : τ} (hs : Rel s t ∨ Bad s) :
    Coupled (fun r r' => (r.1 = r'.1 ∧ Rel r.2 r'.2) ∨ Bad r.2) 1 0 (lawWith h c s) (lawWith h' c t) := by
  induction c generalizing s t with
  | ret a =>
    rcases hs with hs | hs
    · exact Coupled.pure (.inl ⟨rfl, hs⟩)
    · exact Coupled.pure (.inr hs)
  | draw l k ih =>
    rcases hs with hs | hs
    · have := (Coupled.refl l).bind (Rel₂ := fun r r' => (r.1 = r'.1 ∧ Rel r.2 r'.2) ∨ Bad r.2)
        (f := fun b => lawWith h (k b) s) (f' := fun b => lawWith h' (k b) t) fun b b' e => by subst e; exact ih b (.inl hs)
      simpa [lawWith] using this
    · exact coupled_bad stay _ t hs _
  | ask x k ih =>
    rcases hs with hs | hs
    · have := (hh x s t hs).bind (Rel₂ := fun r r' => (r.1 = r'.1 ∧ Rel r.2 r'.2) ∨ Bad r.2)
        (f := fun r => lawWith h (k r.1) r.2) (f' := fun r => lawWith h' (k r.1) r.2) fun r r' e => by
          rcases e with ⟨e1, e2⟩ | e
          · rw [← e1]; exact ih r.1 (.inl e2)
          · exact coupled_bad stay _ _ e _
      simpa [lawWith] using this
    · exact coupled_bad stay _ t hs _
/-- The same along a path of calls that meet `ok` while their answers meet `ans`. -/
theorem Path.couples_until {ok : Q → Prop} {ans : (x : Q) → R x → Prop} {post : α → Prop}
    (hh : ∀ x s t, ok x → Rel s t → Coupled (fun r r' => (r.1 = r'.1 ∧ ans x r.1 ∧ Rel r.2 r'.2) ∨ Bad r.2) 1 0 (h x s) (h' x t))
    (stay : ∀ x s, Bad s → ∀ r ∈ (h x s).support, Bad r.2) {c : Prog Q R α} (hc : Path ok ans post c) {s : σ} {t : τ}
    (hs : Rel s t ∨ Bad s) :
    Coupled (fun r r' => (r.1 = r'.1 ∧ post r.1 ∧ Rel r.2 r'.2) ∨ Bad r.2) 1 0 (lawWith h c s) (lawWith h' c t) := by
  induction c generalizing s t with
  | ret a =>
    rcases hs with hs | hs
    · exact Coupled.pure (.inl ⟨rfl, hc, hs⟩)
    · exact Coupled.pure (.inr hs)
  | draw l k ih =>
    rcases hs with hs | hs
    · have := (Coupled.refl l).bind (Rel₂ := fun r r' => (r.1 = r'.1 ∧ post r.1 ∧ Rel r.2 r'.2) ∨ Bad r.2)
        (f := fun b => lawWith h (k b) s) (f' := fun b => lawWith h' (k b) t) fun b b' e => by
          subst e; exact ih b (hc b) (.inl hs)
      simpa [lawWith] using this
    · exact coupled_bad stay _ t hs _
  | ask x k ih =>
    rcases hs with hs | hs
    · have := (hh x s t hc.1 hs).bind (Rel₂ := fun r r' => (r.1 = r'.1 ∧ post r.1 ∧ Rel r.2 r'.2) ∨ Bad r.2)
        (f := fun r => lawWith h (k r.1) r.2) (f' := fun r => lawWith h' (k r.1) r.2) fun r r' e => by
          rcases e with ⟨e1, e2, e3⟩ | e
          · rw [← e1]; exact ih r.1 (hc.2 r.1 e2) (.inl e3)
          · exact coupled_bad stay _ _ e _
      simpa [lawWith] using this
    · exact coupled_bad stay _ t hs _
end Gyre.Keyed.Typed.Lifted
