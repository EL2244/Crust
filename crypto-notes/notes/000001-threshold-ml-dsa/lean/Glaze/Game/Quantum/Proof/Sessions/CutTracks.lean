import Glaze.Game.Proof.Sessions.Runs
/-! # Programs whose calls keep a discipline on a state that the calls move -/
noncomputable section
namespace Glaze.Game.Quantum.Sessions.Cutting
open Common
open Sess (Runs)
variable {Q Q' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type}

/-- A call needs `pre`, moves the state by `next`, and gets an answer that meets `fair`. -/
structure Duty (R : Q → Type) (σ : Type) where (pre : Q → σ → Prop) (next : Q → σ → σ) (fair : (x : Q) → R x → Prop)
/-- On each path with fair answers the calls meet `pre`, and the result and the last state meet `P`. -/
def Duty.Tracks (d : Duty R σ) : Prog Q R α → σ → (α → σ → Prop) → Prop
  | .ret a, s, P => P a s
  | .draw p k, s, P => ∀ b ∈ p.support, d.Tracks (k b) s P
  | .ask x k, s, P => d.pre x s ∧ ∀ r, d.fair x r → d.Tracks (k r) (d.next x s) P
/-- The call needs nothing and moves nothing. -/
def Duty.Idle (d : Duty R σ) (x : Q) : Prop := ∀ s, d.pre x s ∧ d.next x s = s
namespace Duty.Tracks
variable {d : Duty R σ} {d' : Duty R' σ} {s : σ} {P P₂ : α → σ → Prop} {P' : β → σ → Prop} {p : Prog Q R α}
theorem bind {f : α → Prog Q R β} (h : d.Tracks p s P) (hf : ∀ a s', P a s' → d.Tracks (f a) s' P') : d.Tracks (p >>= f) s P' := by
  induction p generalizing s with
  | ret a => exact hf a s h
  | draw l k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r hr => ih r (h.2 r hr)⟩
theorem mono (h : d.Tracks p s P) (l : ∀ a s', P a s' → P₂ a s') : d.Tracks p s P₂ := by
  rw [← bind_pure p]; exact h.bind l
theorem map {f : α → β} (h : d.Tracks p s fun a => P' (f a)) : d.Tracks (f <$> p) s P' := h.bind fun _ _ h => h
theorem ite {c : Prop} {_ : Decidable c} {p' : Prog Q R α} (h : c → d.Tracks p s P) (h' : ¬ c → d.Tracks p' s P) :
    d.Tracks (if c then p else p') s P := by split_ifs with e; exacts [h e, h' e]
theorem idle {T : α → Prop} (h : Runs d.Idle T p) : d.Tracks p s fun a s' => T a ∧ s' = s := by
  induction p with
  | ret a => exact ⟨h, rfl⟩
  | draw l k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact ⟨(h.1 s).1, fun r _ => by rw [(h.1 s).2]; exact ih r (h.2 r)⟩
theorem idle_bind {T : α → Prop} {f : α → Prog Q R β} (h : Runs d.Idle T p) (hf : ∀ a, T a → d.Tracks (f a) s P') :
    d.Tracks (p >>= f) s P' := (idle h).bind fun a _ e => e.2 ▸ hf a e.1
/-- A host that does what the discipline above promises. -/
theorem serve {h : (x : Q) → τ → Prog Q' R' (R x × τ)} {J : τ → Prop}
    (hh : ∀ x t s, J t → d.pre x s → d'.Tracks (h x t) s fun r s' => d.fair x r.1 ∧ s' = d.next x s ∧ J r.2)
    (hp : d.Tracks p s P) {t : τ} (ht : J t) : d'.Tracks (p.serve h t) s fun r s' => P r.1 s' ∧ J r.2 := by
  induction p generalizing s t with
  | ret a => exact ⟨hp, ht⟩
  | draw l k ih => exact fun b hb => ih b (hp b hb) ht
  | ask x k ih => exact (hh x t s ht hp.1).bind fun r _ e => e.2.1 ▸ ih r.1 (hp.2 r.1 e.1) e.2.2
/-- A host that keeps a relation between its state and that of the discipline, around any program. -/
theorem around {h : (x : Q) → τ → Prog Q' R' (R x × τ)} {J : τ → σ → Prop}
    (hh : ∀ x t s, J t s → d'.Tracks (h x t) s fun r => J r.2) (p : Prog Q R α) {t : τ} (ht : J t s) :
    d'.Tracks (p.serve h t) s fun r => J r.2 := by
  induction p generalizing s t with
  | ret a => exact ht
  | draw l k ih => exact fun b _ => ih b ht
  | ask x k ih => exact (hh x t s ht).bind fun r _ e => ih r.1 e
end Duty.Tracks
end Glaze.Game.Quantum.Sessions.Cutting
