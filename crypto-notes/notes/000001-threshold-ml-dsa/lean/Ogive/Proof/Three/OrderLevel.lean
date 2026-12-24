import Ogive.Proof.Plan.ThreeTidy
import Ogive.Proof.Shared.CallsLogic
import AllLive.Proof.Tools.Early
/-! # A check that never fails changes nothing -/
noncomputable section
namespace Ogive.Three.Proof.OrderStep
open Classical Finset Function Common Common.Hop Three.Front
open AllLive.Proof (bind_congr_leaves leaves_then leaves_bind' leaves_map')
variable {Γ : Setting} (v : Way) (l : ℕ)

theorem verdicts_level (A P pid s t d₁ mu) (x : List Attempt) (k live) :
    verdicts (Γ := Γ) { v with level := l } A P pid s t d₁ mu x k live = verdicts v A P pid s t d₁ mu x k live := by
  induction x generalizing k live with
  | nil => rfl
  | cons x r ih => simp only [verdicts, ih]; rfl
theorem step_level (a x₀) (x : Op Γ) (β e) : step { v with level := l } a x₀ x β e = step v a x₀ x β e := by
  cases x with
  | list i r places =>
    simp only [step]; split
    · simp only [list, verdicts_level]
    · rfl
  | _ => rfl
/-- The results of a served program meet what its results meet. -/
theorem leaves_served {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {p : Prog Q R α} (h : Leaves P p)
    (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) : Leaves (fun r => P r.1) (p.serve k s) := by
  induction p generalizing s with
  | ret a => exact h
  | draw q c ih => exact fun b => ih b (h b) s
  | ask x c ih => exact leaves_bind' fun r => ih r.1 (h r.1) r.2
theorem leaves_host {x : Op Γ} {s : All Γ} {P : Both Γ x.Reply → Prop} (h : Leaves P (answer v s.1 s.2.1 x s.2.2.1 s.2.2.2.1)) :
    Leaves (fun y => y.2.1 = s.1 ∧ y.2.2.1 = s.2.1 ∧ P (y.1, y.2.2.2.1, y.2.2.2.2.1)) (host v x s) :=
  leaves_then (leaves_served h _ _) fun _ hy => ⟨rfl, rfl, hy⟩
variable {v l}
theorem answer_level {a x₀} {x : Op Γ} {β e} (h : e.Fine → (Allowed β e v.level x ↔ Allowed β e l x)) :
    answer { v with level := l } a x₀ x β e = answer v a x₀ x β e := by
  unfold answer
  by_cases c : e.odd ∨ e.lost
  · rw [if_pos c, if_pos c]
  · rw [if_neg c, if_neg c, step_level]
    exact if_congr (h ⟨fun o => c (.inl o), fun o => c (.inr o)⟩).symm rfl rfl
/-- If an invariant of the books gives the checks of the level l, the games are equal. -/
theorem hop_level (Inv : Books Γ → Extra Γ → Prop) (first : Inv .start .start)
    (keep : ∀ a x₀ x β e, Inv β e → Leaves (fun y => Inv y.2.1 y.2.2) (answer v a x₀ x β e))
    (allow : ∀ x β e, Inv β e → e.Fine → (Allowed β e v.level x ↔ Allowed β e l x)) (B : Caller Γ) :
    (vaultGame Γ v).chance B = (vaultGame Γ { v with level := l }).chance B := by
  have run (p : Prog (Op Γ) Op.Reply Forgery) : ∀ s : All Γ, Inv s.2.2.1 s.2.2.2.1 → p.serve (host { v with level := l }) s = p.serve (host v) s := by
    induction p with
    | ret a => intro _ _; rfl
    | draw q k ih => intro s h; exact congrArg _ (funext fun b => ih b s h)
    | ask x k ih =>
      intro s h
      show (host _ x s >>= fun r => (k r.1).serve _ r.2) = host v x s >>= fun r => (k r.1).serve _ r.2
      have e : host { v with level := l } x s = host v x s := by unfold host; rw [answer_level (allow x _ _ h)]
      rw [e]
      exact bind_congr_leaves (leaves_host v (keep s.1 s.2.1 x _ _ h)) fun r hr => ih r.1 r.2 hr.2.2
  unfold vaultGame
  rw [chance_on, chance_on]
  have : play start (host { v with level := l }) (final { v with level := l }) B = play start (host v) (final v) B := by
    refine bind_congr_leaves (P := fun y : (Rho × Mat) × All Γ => Inv y.2.2.2.1 y.2.2.2.2.1) (fun _ _ => by exact first) fun y hy => ?_
    rw [run _ _ hy]; rfl
  rw [this]
end Ogive.Three.Proof.OrderStep
