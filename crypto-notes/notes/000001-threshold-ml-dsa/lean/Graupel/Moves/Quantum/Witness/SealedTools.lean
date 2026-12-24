import Graupel.Moves.Witness.LimitCca
import Common.Tools.Law
import Quantum.Puncture.Proof.Base
/-! # Paths that follow draws inside their supports, and watched runs -/
noncomputable section
namespace Graupel.Reshare.Moves.Steady.Control.Slots
open Classical Function Common Graupel.Reshare.Moves.Control.Paths
open scoped ENNReal Matrix
variable {Q Q' Z α β σ τ ρ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}

/-- As Walk, where a draw gives the values in its support alone. -/
def Trek (u : Rule R σ) : Prog Q R α → σ → (α → Prop) → Prop
  | .ret a, _, P => P a
  | .draw d k, s, P => ∀ b ∈ d.support, Trek u (k b) s P
  | .ask x k, s, P => u.pre x s ∧ ∀ r s', u.rel x s r s' → Trek u (k r) s' P
variable {u : Rule R σ} {u' : Rule R' ρ}
theorem trek_bind {p : Prog Q R α} {f : α → Prog Q R β} {s P} (h : Walk u p s fun y => Trek u (f y.1) y.2 P) : Trek u (p >>= f) s P := by
  induction p generalizing s with
  | ret a => exact h
  | draw q k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r s' e => ih r (h.2 r s' e)⟩
theorem Trek.map {p : Prog Q R α} {f : α → β} {s} {P : β → Prop} (h : Trek u p s fun a => P (f a)) : Trek u (f <$> p) s P := by
  induction p generalizing s with
  | ret a => exact h
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask x k ih => exact ⟨h.1, fun r s' e => ih r (h.2 r s' e)⟩
theorem trek_leaves {p : Prog Q R α} {s P} (all : ∀ x s, u.pre x s) (h : Leaves P p) : Trek u p s P := by
  induction p generalizing s with
  | ret a => exact h
  | draw q k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact ⟨all x s, fun r s' _ => ih r (h r)⟩
theorem Trek.serve {g : (x : Q) → τ → Prog Q' R' (R x × τ)} {Sim : σ → ρ → Prop} {p : Prog Q R α} {s P t v}
    (step : ∀ x s t v, Sim s v → u.pre x s → Walk u' (g x t) v fun y => ∃ s', u.rel x s y.1.1 s' ∧ Sim s' y.2)
    (h : Trek u p s P) (i : Sim s v) : Trek u' (p.serve g t) v fun y => P y.1 := by
  induction p generalizing s t v with
  | ret a => exact h
  | draw q k ih => exact fun b m => ih b (h b m) i
  | ask x k ih => exact trek_bind ((step x s t v i h.1).mono fun y ⟨s', a, b⟩ => ih _ (h.2 _ s' a) b)
theorem Trek.via {g : (x : Q) → Prog Q' R' (R x)} {Sim : σ → ρ → Prop} {p : Prog Q R α} {s P v}
    (step : ∀ x s v, Sim s v → u.pre x s → Walk u' (g x) v fun y => ∃ s', u.rel x s y.1 s' ∧ Sim s' y.2)
    (h : Trek u p s P) (i : Sim s v) : Trek u' (p.via g) v P := by
  induction p generalizing s v with
  | ret a => exact h
  | draw q k ih => exact fun b m => ih b (h b m) i
  | ask x k ih => exact trek_bind ((step x s v i h.1).mono fun y ⟨s', a, b⟩ => ih _ (h.2 _ s' a) b)
theorem Trek.aside (ν : (z : Z) → PMF (V z)) {p : Prog (Q ⊕ Z) (Two R V) α} {s P} (h : Trek (u.beside V) p s P) : Trek u (aside ν p) s P := by
  refine Trek.map (Trek.serve (Sim := fun s v => v = s) (g := keeps ν) ?_ h rfl)
  rintro (x | z) s T _ rfl a
  · exact ⟨a, fun r s' e => ⟨s', e, rfl⟩⟩
  · cases e : T z <;> simp only [keeps, e]
    exacts [fun _ => ⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩]

/-- While the budget lasts, each call that mark names spends one and gets no answer in W. -/
def spare (mark : Z → Prop) (W : (z : Z) → V z → Prop) : Rule V ℕ :=
  ⟨fun _ _ => True, fun z n v n' => if mark z then n' = n - 1 ∧ (0 < n → ¬ W z v) else n' = n⟩
theorem seldom {ν : (z : Z) → PMF (V z)} {mark : Z → Prop} {W : (z : Z) → V z → Prop} {ε : ℝ≥0∞}
    (hw : ∀ z, mark z → mean (ν z) (fun v => ind (W z v)) ≤ ε) {p : Prog Z V Prop} {n : ℕ} (h : Trek (spare mark W) p n Not) :
    lazy ν p (fun _ => none) True ≤ n * ε := by
  suffices ∀ T : (z : Z) → Option (V z), (0 < n → ∀ z, mark z → ∀ v ∈ T z, ¬ W z v) → lazy ν p T True ≤ n * ε from this _ fun _ _ _ => nofun
  induction p generalizing n with
  | ret a => intro T _; exact (PMF.pure_apply_of_ne a True fun e => h (e ▸ trivial)).trans_le zero_le
  | draw d k ih => exact fun T c => (mean_bind_apply ..).trans_le (mean_le _ fun a m => ih a (h a m) T c)
  | ask z k ih =>
    intro T c
    have less : ((n - 1 : ℕ) : ℝ≥0∞) * ε ≤ n * ε := by gcongr; omega
    have known (v) (T' : (z : Z) → Option (V z)) (good : mark z → 0 < n → ¬ W z v) (c' : 0 < n → ∀ z, mark z → ∀ v ∈ T' z, ¬ W z v) :
        lazy ν (k v) T' True ≤ (if mark z then n - 1 else n : ℕ) * ε := by
      refine ih v (h.2 v _ ?_) T' fun pos => c' (by split_ifs at pos <;> omega)
      show ite _ _ _
      split_ifs with m
      exacts [⟨rfl, good m⟩, rfl]
    cases e : T z with
    | some v =>
      simp only [lazy, e]
      exact (known v T (fun m pos => c pos z m v e) c).trans (by split_ifs; exacts [less, le_rfl])
    | none =>
      simp only [lazy, e]
      have fresh (v) (good : mark z → 0 < n → ¬ W z v) := known v (update T z (some v)) good fun pos z' m v' i => by
        by_cases e : z' = z
        · subst e; rw [update_self] at i; cases i; exact good m pos
        · exact c pos z' m v' (by rwa [update_of_ne e] at i)
      refine (mean_bind_apply ..).trans_le ?_
      by_cases m : mark z ∧ 0 < n
      · refine (mean_mono (g' := fun v => (n - 1 : ℕ) * ε + ind (W z v)) _ fun v _ => ?_).trans ?_
        · by_cases w : W z v
          · rw [ind_pos w]; exact (PMF.coe_le_one ..).trans le_add_self
          · exact ((fresh v fun _ _ => w).trans (by rw [if_pos m.1])).trans le_self_add
        · rw [mean_add, mean_const]
          refine (add_le_add_right (hw z m.1) _).trans_eq ?_
          rw [show n = n - 1 + 1 by omega, Nat.add_sub_cancel, Nat.cast_succ, add_one_mul]
      · exact mean_le _ fun v _ => (fresh v fun a b => (m ⟨a, b⟩).elim).trans (by split_ifs; exacts [less, le_rfl])

/-! ## Watched runs -/
open Quantum (Regs Tree after after_ask after_bind shadow_after born mass)
open Quantum.Puncture (Verdict watch test test_one Meets)
variable {S : Regs} {h : (x : Q) → τ → Prog Q' R' (R x × τ)} {mine rest : τ → Q → Prop}
/-- The run ends with no find. -/
def Unfound (v : Verdict β) : Prop := ¬ ∃ b, v = .found b
theorem watch_after {fin : β → τ → Prog Q' R' α} {Sim : σ → τ → ρ → Prop} {γ : Type} {p : Prog Q R γ} {k : γ → Tree S Q R β} {ψ s t v}
    (step : ∀ x s t v, Sim s t v → u.pre x s → ¬ mine t x ∧
      (¬ rest t x → Walk u' (h x t) v fun y => ∃ s', u.rel x s y.1.1 s' ∧ Sim s' y.1.2 y.2))
    (w : Walk u p s fun y => ∀ t v, Sim y.2 t v → Trek u' ((watch h fin mine rest (k y.1) t).shadow ψ) v Unfound) (i : Sim s t v) :
    Trek u' ((watch h fin mine rest (after p k) t).shadow ψ) v Unfound := by
  induction p generalizing s t v with
  | ret a => exact w t v i
  | draw q f ih => exact fun b _ => ih b (w b) i
  | ask x f ih =>
    obtain ⟨a, b⟩ := step x s t v i w.1
    rw [after_ask, watch, if_neg a]
    split_ifs with c
    · exact nofun
    rw [shadow_after]
    exact trek_bind ((b c).mono fun y ⟨s', e, j⟩ => ih _ (w.2 _ s' e) j)
theorem serve_after {H : (x : Q) → τ → Prog Q' R' (R x × τ)} {fin : α → τ → Prog Q' R' β} {γ : Type} (p : Prog Q R γ) (k : γ → Tree S Q R α) (t) :
    (after p k).serve H fin t = after (p.serve H t) fun r => (k r.1).serve H fin r.2 := by
  induction p generalizing t with
  | ret a => rfl
  | draw q f ih => exact congrArg (Tree.draw q) (funext fun b => ih b t)
  | ask x f ih => exact (congrArg (after (H x t)) (funext fun r => ih r.1 r.2)).trans (after_bind ..).symm
/-- A layer whose routines ask for no point of mine ends with no find. -/
theorem watch_layer {l} {f : S.X → Prog Q R S.V} {b : β} {ψ t v} (all : ∀ x s, u'.pre x s) (none' : ∀ x, ¬ Quantum.Puncture.Asks (mine t) (f x)) :
    Trek u' ((watch h (fun a _ => .ret a) mine rest (.layer l f (.ret b)) t).shadow ψ) v Unfound := by
  intro o m
  match o with
  | 0 => exact trek_leaves all ((Adaptive.Control.top _).bind fun _ _ => nofun)
  | 2 => exact nofun
  | 1 =>
    refine absurd m ?_
    unfold born
    dsimp only
    split_ifs
    · have z : test (Meets (mine t) l f) (Meets (rest t) l f) 1 *ᵥ ψ = 0 := (test_one ..).trans (funext fun z => if_neg fun ⟨_, _, a⟩ => none' _ a)
      simp [z, mass]
    · simp
theorem watch_layer' {l} {f : S.X → Prog Q R S.V} {p : Prog Q R β} {b : β} {ψ t v} (e : p = .ret b) (all : ∀ x s, u'.pre x s)
    (none' : ∀ x, ¬ Quantum.Puncture.Asks (mine t) (f x)) :
    Trek u' ((watch h (fun a _ => .ret a) mine rest (.layer l f (after p .ret)) t).shadow ψ) v Unfound := e ▸ watch_layer all none'
end Graupel.Reshare.Moves.Steady.Control.Slots
