import Shared.QueryTrees.Proof.Mean
import QuorumLock.Proof.Hiding.BadEvents
/-! # Programming a uniform table -/
open scoped ENNReal BigOperators Classical
set_option linter.unusedSectionVars false
namespace QuorumLock
open Shared.QueryTrees

section gen
variable {I L O α : Type} [DecidableEq I] [DecidableEq L]

theorem upd_none {D : I → Option O} {i j : I} {o : O} (h : Function.update D i (some o) j = none) :
    j ≠ i ∧ D j = none := by
  by_cases e : j = i
  · subst e; simp at h
  · exact ⟨e, by rwa [Function.update_of_ne e] at h⟩

theorem upd_false {U : L → Bool} {l m : L} (h : Function.update U l true m = false) : m ≠ l ∧ U m = false := by
  by_cases e : m = l
  · subst e; simp at h
  · exact ⟨e, by rwa [Function.update_of_ne e] at h⟩

theorem getD_congr {D : I → Option O} {T T' : I → O} (h : ∀ i, D i = none → T i = T' i) (i : I) :
    (D i).getD (T i) = (D i).getD (T' i) := by
  cases e : D i with
  | none => simpa using h i e
  | some o => rfl

end gen

end QuorumLock

open scoped ENNReal BigOperators
set_option linter.unusedSectionVars false
namespace QuorumLock
open Shared.QueryTrees

section gen
variable {I L O α : Type} [DecidableEq I] [DecidableEq L]

abbrev Read (I L O : Type) := I ⊕ L × I × Equiv.Perm O
def readAt : Read I L O → I := Sum.elim id fun p => p.2.1

noncomputable def stopped (T : I → O) (src : L → I → Equiv.Perm O → O) :
    Alg (Read I L O) O α → (I → Option O) → (L → Bool) → α ⊕ L
  | .ret x, _, _ => .inl x
  | .ask (.inl i) k, D, U => stopped T src (k ((D i).getD (T i))) (Function.update D i (some ((D i).getD (T i)))) U
  | .ask (.inr (l, i, π)) k, D, U =>
    if D i = none ∧ U l = false then
      stopped T src (k (src l i π)) (Function.update D i (some (src l i π))) (Function.update U l true)
    else .inr l

theorem stopped_real (T : I → O) : ∀ (t : Alg (Read I L O) O α) (D : I → Option O) (U : L → Bool) (x : α),
    (∀ i o, D i = some o → T i = o) → stopped T (fun _ i _ => T i) t D U = .inl x → t.run (fun q => T (readAt q)) = x
  | .ret y, _, _, x, _, h => by simpa [stopped] using h
  | .ask (.inl i) k, D, U, x, hD, h => by
    have e : (D i).getD (T i) = T i := by
      cases e : D i with
      | none => rfl
      | some o => exact (hD i o e).symm
    simp only [stopped, e] at h
    refine stopped_real T (k (T i)) _ U x (fun j o hj => ?_) h
    by_cases ej : j = i
    · subst ej; simpa using hj
    · rw [Function.update_of_ne ej] at hj; exact hD j o hj
  | .ask (.inr (l, i, π)) k, D, U, x, hD, h => by
    simp only [stopped] at h
    split_ifs at h
    refine stopped_real T (k (T i)) _ _ x (fun j o hj => ?_) h
    by_cases ej : j = i
    · subst ej; simpa using hj
    · rw [Function.update_of_ne ej] at hj; exact hD j o hj

theorem stopped_congr (T T' : I → O) (src src' : L → I → Equiv.Perm O → O) :
    ∀ (t : Alg (Read I L O) O α) (D : I → Option O) (U : L → Bool),
    (∀ i, D i = none → T i = T' i) → (∀ l i π, U l = false → D i = none → src l i π = src' l i π) →
    stopped T src t D U = stopped T' src' t D U
  | .ret _, _, _, _, _ => rfl
  | .ask (.inl i) k, D, U, h1, h2 => by
    simp only [stopped, getD_congr h1 i]
    exact stopped_congr T T' src src' _ _ U (fun j hj => h1 j (upd_none hj).2)
      fun l j π hl hj => h2 l j π hl (upd_none hj).2
  | .ask (.inr (l, i, π)) k, D, U, h1, h2 => by
    simp only [stopped]
    split_ifs with hc
    · rw [h2 l i π hc.2 hc.1]
      exact stopped_congr T T' src src' _ _ _ (fun j hj => h1 j (upd_none hj).2)
        fun m j π' hm hj => h2 m j π' (upd_false hm).2 (upd_none hj).2
    · rfl

variable [Fintype I] [Fintype L] [Fintype O] [Nonempty O]

theorem stopped_planted : ∀ (t : Alg (Read I L O) O α) (D : I → Option O) (U : L → Bool) (g : α ⊕ L → ℝ≥0∞),
    Ex (unif (I → O)) (fun T => g (stopped T (fun _ i _ => T i) t D U)) =
      Ex (unif (I → O)) fun T => Ex (unif (L → O)) fun e => g (stopped T (fun l _ π => π (e l)) t D U)
  | .ret x, D, U, g => by simp [stopped]
  | .ask (.inl i) k, D, U, g => by
    cases h : D i with
    | some o =>
      simp only [stopped, h, Option.getD_some]
      exact stopped_planted (k o) _ U g
    | none =>
      rw [Ex_ufun_update i, Ex_ufun_update i (fun T => Ex (unif (L → O)) fun e => g (stopped T (fun l _ π => π (e l)) _ D U))]
      refine Ex_congr _ fun u => ?_
      simp only [stopped, h, Option.getD_none, Function.update_self]
      refine Eq.trans (Ex_congr _ fun T => ?_) ((stopped_planted (k u) (Function.update D i (some u)) U g).trans
        (Ex_congr _ fun T => Ex_congr _ fun e => ?_))
      · exact congrArg g (stopped_congr _ _ _ _ _ _ _ (fun j hj => Function.update_of_ne (upd_none hj).1 _ _)
          fun l j _ _ hj => Function.update_of_ne (upd_none hj).1 _ _)
      · exact congrArg g (stopped_congr _ _ _ _ _ _ _ (fun j hj => (Function.update_of_ne (upd_none hj).1 _ _).symm)
          fun _ _ _ _ _ => rfl)
  | .ask (.inr (l, i, π)) k, D, U, g => by
    by_cases hc : D i = none ∧ U l = false
    · have e2 : (Ex (unif (I → O)) fun T => Ex (unif (L → O)) fun e =>
            g (stopped T (fun l _ π => π (e l)) (.ask (.inr (l, i, π)) k) D U)) =
          Ex (unif O) fun u => Ex (unif (I → O)) fun T => Ex (unif (L → O)) fun e =>
            g (stopped T (fun l _ π => π (e l)) (k u) (Function.update D i (some u)) (Function.update U l true)) := by
        rw [Ex_comm (unif O)]
        refine Ex_congr _ fun T => ?_
        rw [Ex_ufun_update l]
        rw [← Ex_unif_equiv π (fun u => Ex (unif (L → O)) fun e =>
          g (stopped T (fun l _ π => π (e l)) (k u) (Function.update D i (some u)) (Function.update U l true)))]
        refine Ex_congr _ fun u => Ex_congr _ fun e => ?_
        simp only [stopped, if_pos hc, Function.update_self]
        exact congrArg g (stopped_congr _ _ _ _ _ _ _ (fun _ _ => rfl)
          fun m _ _ hm _ => by rw [Function.update_of_ne (upd_false hm).1])
      rw [e2, Ex_ufun_update i]
      refine Ex_congr _ fun u => ?_
      simp only [stopped, if_pos hc, Function.update_self]
      refine Eq.trans (Ex_congr _ fun T => ?_) (stopped_planted (k u) (Function.update D i (some u)) (Function.update U l true) g)
      exact congrArg g (stopped_congr _ _ _ _ _ _ _ (fun j hj => Function.update_of_ne (upd_none hj).1 _ _)
        fun l j _ _ hj => Function.update_of_ne (upd_none hj).1 _ _)
    · simp only [stopped, if_neg hc, Ex_const]
end gen

end QuorumLock
