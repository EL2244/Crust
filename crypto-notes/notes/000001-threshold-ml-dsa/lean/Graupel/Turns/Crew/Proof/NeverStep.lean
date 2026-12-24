import Graupel.Turns.Crew.Proof.Plan
import Graupel.Witness.RunBase
import Common.Hops.Proof.Basic
import Common.Hops.Proof.LawVal
/-! # Graupel by turns: what a step of Graupel leaves of a signing run -/
noncomputable section
namespace Graupel.Turns.Crew.Guard
open Classical Finset Function Common Common.Hop Graupel.Control
variable {E : Evaluator} {Q Z α β σ : Type} {R : Q → Type} {V : Z → Type} {g : (z : Z) → V z}

theorem sure_of_leaves {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) : Sure g p P := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b _ => ih b (h b)
  | ask z k ih => exact ih _ (h _)
theorem leaves_via {P : α → Prop} {p : Prog Q R α} (u : Leaves P p) (r : (x : Q) → Prog Z V (R x)) : Leaves P (p.via r) := by
  induction p with
  | ret a => exact u
  | draw q k ih => exact fun b => ih b (u b)
  | ask x k ih => exact leaves_bind (p := r x) (leaves_true _) fun y _ => ih y (u y)
theorem sure_serve {I : σ → Prop} {h : (x : Q) → σ → Prog Z V (R x × σ)} (step : ∀ x s, I s → Sure g (h x s) fun y => I y.2)
    (p : Prog Q R α) : ∀ s, I s → Sure g (p.serve h s) fun y => I y.2 := by
  induction p with
  | ret a => exact fun _ i => i
  | draw q k ih => exact fun s i b _ => ih b s i
  | ask x k ih => exact fun s i => Sure.bind (p := h x s) (step x s i) fun y j => ih y.1 y.2 j
theorem fixed_false {p : Prog Z V Bool} (h : Sure g p (· = false)) : fixed g p true = 0 := by
  induction p with
  | ret a => exact PMF.pure_apply_of_ne _ _ fun e => by cases e.trans h
  | draw q k ih =>
    refine (PMF.bind_apply ..).trans (ENNReal.tsum_eq_zero.2 fun b => ?_)
    by_cases m : b ∈ q.support
    · rw [ih b (h b m), mul_zero]
    · rw [not_not.1 m, zero_mul]
  | ask z k ih => exact ih _ h

/-- The step keeps the secrets and the other runs, opens no run, and sends shares of v only on the party's own openers. -/
def Keeps (s : State E) (r : ℕ) (x : Graupel.Input) (y : Graupel.Output × State E) : Prop :=
  y.2.secrets = s.secrets ∧ (∀ r', r' ≠ r → y.2.run r' = s.run r') ∧
  (∀ t rid v μ b k, y.2.run r = .opened t rid v μ b k → s.run r = .opened t rid v μ b k) ∧
  ∀ z, y.1 = .valueShares z → ∃ t rid v μ b k o, s.run r = .opened t rid v μ b k ∧ x = .openers o ∧
    ∀ a, ∀ w ∈ k a, o a s.secrets.id = some w.opener
variable {s : State E} {r : ℕ} {x : Graupel.Input}
theorem put_run {X : Run E} : (s.put r X).run r = X := by simp [State.put]
theorem keeps_put {out : Graupel.Output} {X : Run E} (no : ∀ t rid v μ b k, X ≠ .opened t rid v μ b k)
    (h : ∀ z, out = .valueShares z → ∃ t rid v μ b k o, s.run r = .opened t rid v μ b k ∧ x = .openers o ∧
      ∀ a, ∀ w ∈ k a, o a s.secrets.id = some w.opener) : Keeps s r x (out, s.put r X) :=
  ⟨rfl, fun _ ne => update_of_ne ne .., fun _ _ _ _ _ _ e => (no _ _ _ _ _ _ (put_run.symm.trans e)).elim, h⟩
theorem keeps_store {out : Graupel.Output} {s' : State E} {rid B} (h : Keeps s r x (out, s')) : Keeps s r x (out, s'.store rid B) := h
theorem keeps_refuse : Keeps s r x (.refused, s) := ⟨rfl, fun _ _ => rfl, fun _ _ _ _ _ _ e => e, nofun⟩
theorem step_keeps (no : ∀ a b c d, x ≠ .sign a b c d) : Leaves (Keeps s r x) (Graupel.step s r x) := by
  have cond {c : Prop} {_ : Decidable c} {a b : Graupel.Code E (Graupel.Output × State E)} {P} (h : c → Leaves P a)
      (h' : ¬ c → Leaves P b) : Leaves P (ite c a b) := by split_ifs with u; exacts [h u, h' u]
  unfold Graupel.step
  dsimp only
  split
  case h_5 => exact (no _ _ _ _ rfl).elim
  case h_6 t rid view μ b kept o run =>
    refine cond (fun _ => keeps_refuse) fun _ => cond (fun _ => keeps_store (keeps_put nofun nofun)) fun ok => ?_
    refine leaves_bind (leaves_true _) fun c _ => cond (fun _ => keeps_store (keeps_put nofun nofun)) fun _ => ?_
    exact leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ =>
      keeps_put nofun fun _ _ => ⟨_, _, _, _, _, _, _, run, rfl, fun a => (not_not.1 ok a).2⟩
  all_goals repeat' first
    | exact keeps_refuse
    | exact keeps_put nofun nofun
    | exact keeps_store (keeps_put nofun nofun)
    | with_reducible refine cond (fun _ => ?_) fun _ => ?_
    | with_reducible refine leaves_map _ fun _ => ?_
    | with_reducible refine leaves_bind (leaves_true _) fun _ _ => ?_
    | split
end Graupel.Turns.Crew.Guard
