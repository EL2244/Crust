import Adaptive.GuessLaws
/-! The ends of the games, and the static games as they are stated. -/
namespace Threshold.Moulin.Guess
open Skel Skel.Dist Classical Orc
open E2E (Y)
variable {Q σ : Type} {m : Machine Q σ} {V W : Num → Com} {w : World σ} {K : Clock}

theorem ends_same (h : Inside V W) (h' : ∀ p, Honest W p → Honest V p) :
    ((out V w).NoGood V → (lasting W w).NoGood W) ∧ (∀ pk, (lasting W w).Born m pk → (out V w).Born m pk) ∧
      (∀ pk M, (out V w).Signed V pk M → (lasting W w).Signed W pk M) ∧ ∀ t t' : Time, t'.acts ⊆ t.acts → Calm W K t → Calm V K t' := by
  have e : Honest W = Honest V := funext fun p => propext ⟨h' p, h.2 p⟩
  have pr : (lasting W w).procs = (out V w).procs := by unfold lasting; rw [e]; rfl
  obtain ⟨β, rfl⟩ : ∃ β, W = fixed V β := ⟨_, funext h.1⟩
  refine ⟨fun ⟨r, ns, L, a, b, c⟩ => ⟨r, ns, L, a, fun p x y => ?_, fun p x y => ?_⟩, fun pk x => ?_,
    fun pk M ⟨d, A, L, a, b⟩ => ⟨d, A, L, a, fun i x y => (List.mem_filter.1 (b i x (h' _ y))).1⟩, fun t t' s c d u => ?_⟩
  · rw [pr]; exact b p x (h' p y)
  · unfold World.Cloned; rw [pr]; exact c p x (h' p y)
  · unfold World.Born at x; rw [pr] at x; exact x
  · refine Nat.lt_of_le_of_lt ?_ (c d u)
    rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    refine List.countP_mono_left fun i m x => decide_eq_true ((of_decide_eq_true x).imp (fun b => ?_) fun ⟨v, a, b, z⟩ => ⟨v, a, b, s z⟩)
    exact Classical.byContradiction fun n => (h' (d, i) ⟨List.mem_range.1 m, n⟩).2 b
theorem test_le (O : Q → Y) (f : Bool) {a b : Prop} {_ : Decidable a} {_ : Decidable b} (h : a → b) (T : Prog Q Y Bool) :
    (under O (if f then .ret true else if a then T else .ret false)).E ind ≤ (under O (if f then .ret true else if b then T else .ret false)).E ind := by
  cases f with
  | true => exact Rat.le_refl
  | false =>
    simp only [Bool.false_eq_true, if_false]
    by_cases c : a
    · rw [if_pos c, if_pos (h c)]
    · rw [if_neg c, under_ret]; exact E_nonneg _ ind_nonneg
theorem covered_won (m : Machine Q σ) (v) (O V) : Covered O V (fun _ _ _ => True) fun W o (s : World σ × Unit) => won m W s.1 v o := by
  intro _ w _ _ _ _ h h' _
  obtain ⟨a, b, c, _⟩ := ends_same (m := m) (w := w) (K := ⟨0, 0⟩) h h'
  unfold won
  exact test_le O w.flag (fun x => ⟨fun y => x.1 (a y), b _ x.2.1, fun y => x.2.2 (c _ _ y)⟩) _
theorem covered_wonT (m : Machine Q σ) (K : Clock) (v) (O V) : Covered O V (RT V) (wonT m · K v) := by
  intro _ w _ _ _ _ h h' r
  obtain ⟨a, b, c, d⟩ := ends_same (m := m) (w := w) (K := K) h h'
  unfold wonT
  exact test_le O w.flag (fun x => ⟨x.1.imp (d _ _ r.2.2.2) fun n y => n (a y), b _ x.2.1, fun y => x.2.2 (c _ _ y)⟩) _
theorem plain_st (m : Machine Q σ) : plain.st m = step0 m := rfl
theorem timed_st (m : Machine Q σ) (K : Clock) : (timed K).st m = (stepT m · K) := funext fun W => by rw [stepT_eq]; rfl
theorem via_unit {F : Type} (A : Prog (Cmd Q) Ans F) (w : World σ) :
    A.via (step0 m V) (w, ()) = (A.via (step m V) w).map fun r => (r.1, r.2, ()) := by
  induction A generalizing w with
  | ret x => rfl
  | coin d k ih => exact congrArg (Prog.coin d) (funext fun b => ih b w)
  | ask q k ih => simp only [Prog.via, step0, map_bind', bind_map', ih]
theorem static_plain (v) (A : Moulin.Adv Q) : static plain m V () (fun W o s => won m W s.1 v o) A = succ m V v A := by
  rw [static, plain_st, via_unit, map_bind']; rfl
theorem static_timed {m : Machine XQ σ} (v) (A : Prog (Timed XQ) Ans Forgery) : static (timed K) m V {} (wonT m · K v) A =
    (((A.via (stepT m V K) (start _, {})).bind fun s => wonT m V K v s.1 s.2).run (lazy (MM.univ Y)) []).Pr (·.1) := by
  have e : (inferInstance : DecidableEq XQ) = fun a b => propDecidable (a = b) := funext fun _ => funext fun _ => Subsingleton.elim ..
  rw [static, timed_st, ← e]
end Threshold.Moulin.Guess
