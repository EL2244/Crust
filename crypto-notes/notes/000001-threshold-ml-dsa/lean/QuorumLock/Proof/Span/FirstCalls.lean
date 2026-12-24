import QuorumLock.Proof.Span.Slot
import Shared.QueryTrees.Proof.Mean
/-! # A union bound over inputs in the order of their first call -/
open Finset
open scoped BigOperators ENNReal

namespace QuorumLock.Adaptive
open Shared.QueryTrees

variable {I X α : Type} [DecidableEq I] [Fintype X] [Nonempty X]

def Ev (G : I → X) : Alg I X α → Finset I → (k : ℕ) → (List X → Prop) → Prop
  | .ret _, _, k, R => k = 0 ∧ R []
  | .ask a c, A, k, R =>
    if a ∈ A then Ev G (c (G a)) A k R
    else Ev G (c (G a)) (insert a A) k R ∨ ∃ k', k = k' + 1 ∧ Ev G (c (G a)) (insert a A) k' (fun l => R (G a :: l))

noncomputable def PrL (k : ℕ) (R : List X → Prop) : ℝ≥0∞ := Ex (unif (Fin k → X)) fun u => ind (R (List.ofFn u))

theorem PrL_succ (k : ℕ) (R : List X → Prop) : PrL (k + 1) R = Ex (unif X) fun v => PrL k (fun l => R (v :: l)) := by
  unfold PrL
  rw [← Ex_unif_equiv (Fin.consEquiv fun _ : Fin (k + 1) => X) _, Ex_unif_prod]
  refine Ex_congr _ fun v => Ex_congr _ fun u => ?_
  simp [Fin.consEquiv, List.ofFn_succ]

theorem PrL_zero (R : List X → Prop) : PrL 0 R = ind (R []) := by
  unfold PrL; simp [Ex_const]

def ow (A : Finset I) (g0 G : I → X) : I → X := fun i => if i ∈ A then g0 i else G i

variable [Fintype I]

theorem ev_bound : ∀ (t : Alg I X α) (Q : ℕ), t.Bound (fun _ => True) Q → ∀ (A : Finset I) (g0 : I → X) (k : ℕ)
    (R : List X → Prop),
    Ex (unif (I → X)) (fun G => ind (Ev (ow A g0 G) t A k R)) ≤ (Q.choose k : ℝ≥0∞) * PrL k R
  | .ret _, Q, _, A, g0, k, R => by
    rcases k with _ | k
    · simp only [Ev, true_and, Nat.choose_zero_right, Nat.cast_one, one_mul, PrL_zero]; exact le_of_eq (Ex_const _ _)
    · simp [Ev, ind]
  | .ask a c, Q, hb, A, g0, k, R => by
    obtain ⟨Q', rfl, hc⟩ := (Alg.bound_ask.1 hb).1 trivial
    by_cases ha : a ∈ A
    · have e : ∀ G, Ev (ow A g0 G) (.ask a c) A k R = Ev (ow A g0 G) (c (g0 a)) A k R := by
        intro G; simp only [Ev, if_pos ha, ow]
      simp only [e]
      refine le_trans (ev_bound (c (g0 a)) Q' (hc _) A g0 k R) ?_
      gcongr
      omega
    · have hsplit : ∀ G v, ow A g0 (Function.update G a v) = ow (insert a A) (Function.update g0 a v) G := by
        intro G v; funext i
        by_cases hi : i = a
        · subst hi; simp [ow, ha]
        · by_cases hA : i ∈ A <;> simp [ow, hi, hA, Function.update_of_ne hi]
      have hval : ∀ G v, ow (insert a A) (Function.update g0 a v) G a = v := by intro G v; simp [ow]
      have e : ∀ v G, Ev (ow A g0 (Function.update G a v)) (.ask a c) A k R =
          (Ev (ow (insert a A) (Function.update g0 a v) G) (c v) (insert a A) k R ∨
            ∃ k', k = k' + 1 ∧ Ev (ow (insert a A) (Function.update g0 a v) G) (c v) (insert a A) k' (fun l => R (v :: l))) := by
        intro v G
        simp only [Ev, if_neg ha, hsplit, hval]
      rw [Ex_ufun_update a]
      simp only [e]
      rcases k with _ | k
      · have e0 : ∀ v G, (Ev (ow (insert a A) (Function.update g0 a v) G) (c v) (insert a A) 0 R ∨
            ∃ k', 0 = k' + 1 ∧ Ev (ow (insert a A) (Function.update g0 a v) G) (c v) (insert a A) k' (fun l => R (v :: l))) =
            Ev (ow (insert a A) (Function.update g0 a v) G) (c v) (insert a A) 0 R := by
          intro v G; apply propext; constructor
          · rintro (h | ⟨k', hk, _⟩); exact h; omega
          · exact Or.inl
        simp only [e0]
        refine Ex_le_const _ fun v => le_trans (ev_bound (c v) Q' (hc _) _ _ 0 R) ?_
        simp
      · calc _ ≤ Ex (unif X) fun v => ((Q'.choose (k + 1) : ℝ≥0∞) * PrL (k + 1) R +
              (Q'.choose k : ℝ≥0∞) * PrL k (fun l => R (v :: l))) := by
              refine Ex_mono _ fun v => ?_
              refine le_trans (Ex_mono _ fun G => ind_or _ _) ?_
              rw [Ex_add]
              refine add_le_add (ev_bound (c v) Q' (hc _) _ _ (k + 1) R) ?_
              have hsub : ∀ G, ind (∃ k', k + 1 = k' + 1 ∧ Ev (ow (insert a A) (Function.update g0 a v) G) (c v)
                  (insert a A) k' (fun l => R (v :: l))) ≤
                  ind (Ev (ow (insert a A) (Function.update g0 a v) G) (c v) (insert a A) k (fun l => R (v :: l))) := by
                intro G
                refine ind_mono ?_
                rintro ⟨k', hk, h⟩
                have : k' = k := by omega
                subst this; exact h
              exact le_trans (Ex_mono _ hsub) (ev_bound (c v) Q' (hc _) _ _ k (fun l => R (v :: l)))
          _ = ((Q'.choose (k + 1) : ℝ≥0∞) + (Q'.choose k : ℝ≥0∞)) * PrL (k + 1) R := by
              rw [Ex_add, Ex_const, Ex_const_mul, ← PrL_succ, add_mul]
          _ = ((Q' + 1).choose (k + 1) : ℝ≥0∞) * PrL (k + 1) R := by
              rw [Nat.choose_succ_succ]; push_cast; ring

end QuorumLock.Adaptive
