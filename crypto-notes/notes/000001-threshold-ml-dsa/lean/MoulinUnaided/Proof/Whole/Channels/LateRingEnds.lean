import MoulinUnaided.Proof.Whole.Channels.LateFullBase
open Common
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.Ring
open Classical Finset
open Common (ofCoins)
open MoulinUnaided.Whole.BaseView (Can)
variable {Q Z σ τ α β ι : Type} {R : Q → Type} {V : Z → Type} {step : (x : Q) → σ → R x → σ → Prop}

variable (step) in
def Ends : Coin.Prog Q R α → σ → (α → σ → Prop) → Prop
  | .ret a, s, P => P a s
  | .coin _ k, s, P => ∀ i, Ends (k i) s P
  | .ask x k, s, P => ∀ r s', step x s r s' → Ends (k r) s' P
namespace Ends
variable {p : Coin.Prog Q R α} {s : σ} {P P' : α → σ → Prop}
theorem pure {a : α} (h : P a s) : Ends step (Pure.pure a) s P := h
theorem call {x : Q} {P : R x → σ → Prop} (h : ∀ r s', step x s r s' → P r s') : Ends step (Coin.call x) s P := h
theorem bind {k : α → Coin.Prog Q R β} {P' : β → σ → Prop} (hp : Ends step p s P) (hk : ∀ a s', P a s' → Ends step (k a) s' P') :
    Ends step (p >>= k) s P' := by
  induction p generalizing s with
  | ret a => exact hk _ _ hp
  | coin n k ih => exact fun i => ih i (hp i)
  | ask x k ih => exact fun r s' hs => ih r (hp r s' hs)
theorem mono (hp : Ends step p s P) (h : ∀ a s', P a s' → P' a s') : Ends step p s P' := by
  induction p generalizing s with
  | ret a => exact h _ _ hp
  | coin n k ih => exact fun i => ih i (hp i)
  | ask x k ih => exact fun r s' hs => ih r (hp r s' hs)
theorem map {k : α → β} {P : β → σ → Prop} (hp : Ends step p s fun a => P (k a)) : Ends step (k <$> p) s P :=
  hp.bind fun _ _ => id
theorem ite {c : Prop} [Decidable c] {p' : Coin.Prog Q R α} (h1 : c → Ends step p s P) (h2 : ¬ c → Ends step p' s P) :
    Ends step (if c then p else p') s P := by
  split_ifs with hc
  exacts [h1 hc, h2 hc]
theorem keeps {I : σ → Prop} (hI : ∀ x s r s', step x s r s' → I s → I s') (p : Coin.Prog Q R α) (hs : I s) :
    Ends step p s fun _ => I := by
  induction p generalizing s with
  | ret a => exact hs
  | coin n k ih => exact fun i => ih i hs
  | ask x k ih => exact fun r s' h => ih r (hI x s r s' h hs)
theorem can {ν : (z : Z) → PMF (V z)} {h : (x : Q) → τ → Prog Z V (R x × τ)} (φ : τ → σ)
    (hh : ∀ x t r, Can ν (h x t) r → step x (φ t) r.1 (φ r.2)) {t r} (hp : Ends step p (φ t) P)
    (hr : Can ν ((ofCoins p).serve h t) r) : P r.1 (φ r.2) := by
  induction p generalizing t with
  | ret a => cases hr.pure; exact hp
  | coin n k ih =>
    obtain ⟨T, T', hr⟩ := hr
    obtain ⟨i, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact ih i (hp i) ⟨T, T', hr⟩
  | ask x k ih =>
    obtain ⟨o, h1, h2⟩ := Can.bind (p := h x t) (f := fun o => (ofCoins (k o.1)).serve h o.2) hr
    exact ih o.1 (hp _ _ (hh x t o h1)) h2
variable {T : σ → σ → Prop} (refl : ∀ s, T s s) (trans : ∀ s s' s'', T s s' → T s' s'' → T s s'')
include refl trans
theorem each : ∀ {n : ℕ} {p : Fin n → Coin.Prog Q R α} {P : Fin n → α → σ → Prop} (s₀ : σ), (∀ i a s s', P i a s → T s s' → P i a s') →
    (∀ i s, T s₀ s → Ends step (p i) s fun a s' => T s s' ∧ P i a s') →
    Ends step (Common.each n p) s₀ fun v s => T s₀ s ∧ ∀ i, P i (v i) s
  | 0, _, _, s₀, _, _ => .pure ⟨refl s₀, fun i => i.elim0⟩
  | _ + 1, _, P, s₀, hP, hp => (hp 0 s₀ (refl s₀)).bind fun a s h =>
    (each (P := fun i => P i.succ) s (fun i => hP i.succ) fun i s' h' => hp i.succ s' (trans _ _ _ h.1 h')).bind
      fun _ s' h' => .pure ⟨trans _ _ _ h.1 h'.1, Fin.cases (hP 0 a s s' h.2 h'.1) h'.2⟩
theorem family [Fintype ι] {p : ι → Coin.Prog Q R α} {P : ι → α → σ → Prop} (s₀ : σ) (hP : ∀ i a s s', P i a s → T s s' → P i a s')
    (hp : ∀ i s, T s₀ s → Ends step (p i) s fun a s' => T s s' ∧ P i a s') :
    Ends step (Moulin.Engine.family p) s₀ fun v s => T s₀ s ∧ ∀ i, P i (v i) s :=
  .map ((each refl trans (P := fun i => P ((Fintype.equivFin ι).symm i)) s₀ (fun i => hP _) fun i => hp _).mono
    fun v s h => ⟨h.1, fun i => by simpa using h.2 (Fintype.equivFin ι i)⟩)
theorem allM {p : ι → Coin.Prog Q R Bool} (hp : ∀ i s, Ends step (p i) s fun _ => T s) :
    ∀ (l : List ι) (s : σ), Ends step (l.allM p) s fun _ => T s
  | [], s => .pure (refl s)
  | i :: l, s => (hp i s).bind fun a s' h => by
    cases a
    exacts [.pure h, (allM hp l s').mono fun _ _ => trans _ _ _ h]
end Ends
end MoulinUnaided.Whole.Pairwise.Ring
