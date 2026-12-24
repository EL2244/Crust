import QuorumLock.Proof.Opening.Checks
import QuorumLock.Statement.Opening
import Shared.QueryTrees.Prog
/-! # The game on checks, for programs -/
open scoped ENNReal Classical
namespace QuorumLock.Opening
open Shared.QueryTrees
open Common (Prog lawWith)

theorem Ex_logged {I O α : Type} (G : I → O) (E : I → Prop) : ∀ (A : Alg I O α) (L : List I),
    Ex (lawWith (R := fun _ => O) (fun x calls => PMF.pure (G x, x :: calls)) A.toProg L) (fun r => ind (∃ x ∈ r.2, E x)) =
      ind ((∃ x ∈ A.asked G, E x) ∨ ∃ x ∈ L, E x)
  | .ret a, L => by simp [Alg.toProg, lawWith]
  | .ask i k, L => by
    simp only [Alg.toProg, lawWith, PMF.pure_bind, Alg.asked_ask]
    rw [Ex_logged G E (k (G i)) (i :: L)]
    congr 1
    simp only [List.mem_cons, exists_eq_or_imp]
    exact propext (or_assoc.symm.trans (or_congr_left or_comm))

theorem checks_bind_core : ChecksBind := by
  intro I O J α _ _ _ _ _ _ own names A Q h1 h2 hA
  have key : secondKey own names A True ≤ Q * (Fintype.card O : ℝ≥0∞)⁻¹ := by
    rw [← Ex_ind_true]
    simp only [secondKey, bind, pure, Ex_bind, Ex_pure]
    have e : ∀ G : I → O, Ex (lawWith (R := fun _ => O) (fun x calls => PMF.pure (G x, x :: calls)) (A fun j => G (own j)) [])
        (fun r => ind (∃ x ∈ r.2, ∃ j, names x = some j ∧ x ≠ own j ∧ G x = G (own j))) =
        Ex (indep fun c => trees (A c)) fun t =>
          ind (∃ x ∈ (t fun j => G (own j)).asked G, ∃ j, names x = some j ∧ x ≠ own j ∧ G x = G (own j)) := fun G => by
      rw [Ex_lawWith_trees, Ex_indep_coord (fun c => trees (A c)) (fun j => G (own j))
        fun B => ind (∃ x ∈ B.asked G, ∃ j, names x = some j ∧ x ≠ own j ∧ G x = G (own j))]
      exact Ex_congr _ fun B => (Ex_logged G _ B []).trans (by simp)
    simp only [e]
    rw [Ex_comm]
    refine (Ex_mono_supp _ fun t ht => ?_).trans (Ex_const _ _).le
    exact Checks.checks_bind_tree own h1 names h2 Q t fun c =>
      (bound_of_calls _ (A c) Q (hA c) _ (mem_support_indep ht c)).of_imp fun _ _ => rfl
  have hc : (Fintype.card O : ℝ≥0∞) ≠ 0 := by simp
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (by simpa using hc)) key).trans (le_of_eq ?_)
  simp [div_eq_mul_inv]

end QuorumLock.Opening
