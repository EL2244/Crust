import Common.Hops.Proof.LawVal
import Rime.Proof.OpenForm.Twice
open Common.Hop
noncomputable section
set_option exponentiation.threshold 600
namespace Rime.OpenForm.Blame
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Open
open scoped ENNReal
variable {Z α β : Type} {V : Z → Type} {ℓ : Line} {W : World ℓ.n}

theorem fix_mapM (g : (z : Z) → V z) {f : α → Prog Z V β} {v : α → β} (h : ∀ a, fixed g (f a) = .pure (v a)) (l : List α) :
    fixed g (l.mapM f) = .pure (l.map v) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.mapM_cons, fix_bind, h, PMF.pure_bind, fix_bind, ih, PMF.pure_bind]; rfl
theorem fix_anyM (g : (z : Z) → V z) {f : α → Prog Z V Bool} {v : α → Bool} (h : ∀ a, fixed g (f a) = .pure (v a)) (l : List α) :
    fixed g (l.anyM f) = .pure (l.any v) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.anyM, fix_bind, h, PMF.pure_bind, List.any_cons]
    cases v x
    exacts [ih, rfl]
theorem twins : Twins := fun ℓ W τ s => by
  rw [twin, fix_anyM τ (v := fun l => decide (∃ x ∈ l.drawn.map (label τ l), ∃ y ∈ l.drawn.map (label τ l),
    x ≠ y ∧ seedsAt ℓ W.prf l.a.rootKey x = seedsAt ℓ W.prf l.a.rootKey y)) fun l => by
      rw [fix_bind, fix_mapM τ (v := label τ l) fun _ => rfl, PMF.pure_bind]; rfl]
  congr 1
  rw [Bool.eq_iff_iff, decide_eq_true_iff]; simp [Twin]
instance (z : Point ℓ W) : Countable (Answer ℓ W z) := by
  rcases z with (x | x | x | x) | x
  · cases x <;> try infer_instance
    all_goals next x => cases x <;> infer_instance
  · infer_instance
  · cases x <;> infer_instance
  · infer_instance
  · infer_instance
theorem chance_run (E : State ℓ W → N ℓ W Bool) (A : Attacker ℓ W) :
    (game none id E).chance A = (lazy law (run E A) (fun _ => none) true).toReal :=
  (fixes _ _ _ _ _ _ _ law (pure ((), State.empty)) (answer none id) (fun _ s => E s) A).2.1
theorem lift_three (A : Attacker ℓ W) (p p' p'' : N ℓ W Bool) (c d : ℝ≥0∞) (hc : c ≠ ⊤) (hd : d ≠ ⊤)
    (h : ∀ g, fixed g p true ≤ c * fixed g p' true + fixed g p'' true + d) : (lazy law p (fun _ => none) true).toReal ≤
      c.toReal * (lazy law p' (fun _ => none) true).toReal + (lazy law p'' (fun _ => none) true).toReal + d.toReal :=
  (fixes _ _ _ _ _ _ _ law (pure ((), State.empty)) (answer none id) (fun _ _ => pure true) A).2.2 p p' p'' c d hc hd h
theorem pure_true (p : Prop) [Decidable p] : (PMF.pure (decide p) : PMF Bool) true = one p := by
  by_cases c : p <;> simp [one, c]
theorem joins : Joins := fun sure collides repeats twins => by
  refine ⟨fun ℓ W hL A v m hv hm => ?_, fun ℓ W hF A => le_antisymm ?_ ENNReal.toReal_nonneg⟩
  · obtain ⟨clash, h1, h2⟩ := collides ℓ W
    have key := lift_three A (run guilty A) (run clash A) (run twin A) 1 (m ^ 2 / 2 ^ 385) (by simp)
      (ENNReal.div_ne_top (by simp) (by simp)) fun τ => by
        refine le_trans ?_ (add_le_add_right (repeats ℓ W τ A m hm) _)
        simp only [run_eq, one_mul, ← avg_add, h1, twins ℓ W, pure_true]
        refine avg_mono fun r hr => ?_
        show (PMF.pure r.2.guilty : PMF Bool) true ≤ _ + _ + (PMF.pure (decide (Twice r.2)) : PMF Bool) true
        rw [pure_true]
        cases c : r.2.guilty
        · simp
        · rcases sure ℓ W hL τ A r.2 hr c with h | h | h <;> simp [one, h, le_add_right]
    have := h2 A v m hv hm
    simp only [← chance_run, ENNReal.toReal_one, one_mul, ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast,
      ENNReal.toReal_ofNat] at key
    linarith
  · have key := lift_three A (run twin A) (pure false) (pure false) 0 0 (by simp) (by simp) fun τ => by
      simp only [run_eq, twins ℓ W, pure_true]
      refine (avg_le (c := 0) fun r _ => ?_).trans zero_le
      rw [one, if_neg]
      rintro ⟨l, -, f, -, f', -, h, e⟩
      exact h (hF _ e)
    rw [chance_run]
    simpa [lazy, pure] using key
end Rime.OpenForm.Blame
