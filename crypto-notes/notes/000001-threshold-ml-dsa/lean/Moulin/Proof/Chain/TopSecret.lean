import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Chain.SpecSecret
open Common.Hop
noncomputable section
namespace Moulin.Proof.Chain
open Classical Function Shared.Games Common Moulin.Proof.Box
open Shared.Gauss.Core (leaves_any support_fixed sis_eq checkSis)
variable {I Q α I' Q' α' σ : Type} {R : Q → Type} {R' : Q' → Type}
theorem leaves_served {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) (host : (x : Q) → σ → Prog Q' R' (R x × σ)) (s) :
    Leaves (fun v => P v.1) (p.serve host s) := by
  induction p generalizing s with
  | ret a => exact h
  | draw q k ih => exact fun x => ih x (h x) s
  | ask x k ih => exact leaves_any _ fun r => ih r.1 (h r.1) r.2
theorem leaves_run (L : Layer I R α I' R' α') {P : α → Prop} {P' : α' → Prop} {A : I → Prog Q R α}
    (h : ∀ i, Leaves P (A i)) (l : ∀ a s, P a → Leaves P' (L.last a s)) (i) : Leaves P' (L.run A i) :=
  leaves_bind (leaves_served (leaves_any (L.first i) fun y : I × L.σ =>
    leaves_bind (leaves_served (h y.1) L.host y.2) fun r e => l r.1 r.2 e) _ _) fun _ e => e
theorem silent : Silent := fun C κ B h => by
  have a := leaves_run (toOne C κ) (P' := (·.forgery = none)) h fun o _ e => by
    show Option.bind o.forgery _ = none; rw [e]; rfl
  have b := leaves_run (toCore C) (P' := (·.1 = none)) a fun o _ e => by
    show Option.bind o.forgery _ = none; rw [e]; rfl
  have c := leaves_run (toSis C) (P' := (·.1 = [])) b fun o s e => by
    obtain ⟨f, g⟩ := o
    cases e
    show Leaves _ (upper (lastSis (none, g) s))
    unfold lastSis; cases s.named <;> rfl
  rw [sis_eq, ENNReal.toReal_eq_zero_iff]
  refine .inl (le_antisymm ((lazy_le _ _ (pure false) (pure false) 0 0 fun g => ?_).trans (by simp [lazy_pure])) zero_le)
  refine le_trans (le_of_eq ((PMF.apply_eq_zero_iff ..).2 fun hm => ?_)) zero_le
  refine nomatch support_fixed (E := (· = false)) g (leaves_any _ fun i => ?_) _ hm
  exact leaves_bind (leaves_bind (c i) (P' := fun b : Prop => ¬ b) fun r e _ _ s => by
    have := s.1; rw [e] at this; cases this) fun _ e => decide_eq_false e
end Moulin.Proof.Chain
