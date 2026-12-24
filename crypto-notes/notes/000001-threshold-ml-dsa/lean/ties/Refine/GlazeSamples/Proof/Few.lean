import Refine.GlazeSamples.Proof.Solves
import Refine.GlazeSamples.Proof.Values.Ranges
import Glaze.Samples.Main
/-! # False values pass at few digits -/
noncomputable section
namespace Refine.GlazeSamples.Score.Rare
open Finset Polynomial Passing
open Glaze (F)

theorem kq_field : IsField Kq := Glaze.Samples.Main.polynomial.1

theorem solved_poly (s O G z chi) (w : ℕ → F) (M M' mu U : ℕ → Kq) : ∃ p : Kq[X], p.natDegree ≤ 4 ∧ p.coeff 4 = weighed s O G z (inK <| w ·) 1 chi ∧
    ∀ D, solved s O G z chi (fun p => M p + D * inK (w p)) D (fun i => M' i + D * mu i) U = p.eval D := by
  let g := weighed s O G z (fun p => C (M p) + X * C (inK (w p))) (X : Kq[X]) (chi.map C)
  have top : Top 4 g (weighed s O G z (inK <| w ·) 1 chi) := top_weighed s O G z (fun p =>
    ⟨natDegree_add_le_of_degree_le (by simp) (natDegree_mul_le_of_le natDegree_X_le (natDegree_C _).le), by simp⟩) ⟨natDegree_X_le, coeff_X_one⟩ chi
  have at' (x : Kq) : weighed s O G z (fun p => M p + x * inK (w p)) x chi = g.eval x := by
    have := map_weighed ((aeval x : Kq[X] →ₐ[Kq] Kq).restrictScalars F) s O G z (fun p => C (M p) + X * C (inK (w p))) X (chi.map C)
    simp only [AlgHom.restrictScalars_apply, map_add, map_mul, aeval_C, aeval_X, List.map_map, Function.comp_def, Algebra.algebraMap_self, RingHom.id_apply,
      List.map_id'] at this
    rw [← this, show weighed _ _ _ _ _ _ _ = g from rfl, coe_aeval_eq_eval]
  let r : Kq[X] := C (M' 0) + C (mu 0 - U 0 + M' 1) * X + C (mu 1 - U 1 + M' 2) * X ^ 2 + C (mu 2 - U 2) * X ^ 3
  have hr : r.natDegree ≤ 3 := by unfold r; compute_degree
  refine ⟨g + r, natDegree_add_le_of_degree_le top.1 (hr.trans (by decide)), ?_, fun D => ?_⟩
  · rw [coeff_add, top.2, coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hr), add_zero]
  · simp only [solved, at', sum_range_succ, sum_range_zero, eval_add, r, eval_mul, eval_C, eval_X, eval_pow]; ring

theorem few_digits (s O G z chi) (w : ℕ → F) (M M' mu U : ℕ → Kq) (u : Kq) (h : weighed s O G z (inK <| w ·) (1 : Kq) chi ≠ 0) (S : Finset Kq)
    (hS : ∀ D ∈ S, solved s O G z chi (fun p => M p + D * inK (w p)) D (fun i => M' i + D * mu i) U = u) : S.card ≤ 4 := by
  obtain ⟨p, d, c, e⟩ := solved_poly s O G z chi w M M' mu U
  have : IsDomain Kq := kq_field.isDomain
  have c' : (p - C u).coeff 4 ≠ 0 := by rw [coeff_sub, coeff_C_ne_zero (by decide), sub_zero, c]; exact h
  have n : p - C u ≠ 0 := fun z => c' (by rw [z, coeff_zero])
  have sub : S.val ⊆ (p - C u).roots := fun D m => by
    rw [mem_roots n, IsRoot.def, eval_sub, eval_C, ← e, hS D m, sub_self]
  exact (card_le_degree_of_subset_roots sub).trans ((natDegree_sub_le _ _).trans (max_le d (by simp)))

theorem idle_misses (s O G z) : ∃ c ∈ constraints s O G z (fun _ => (0 : F)) 1, c ≠ 0 :=
  ⟨((0 : F) ^ 2 - 1 ^ 2) * 1 ^ 2, by unfold constraints; simp only [List.mem_append, List.mem_singleton, true_or, or_true], by decide +kernel⟩
theorem few : Few := ⟨rfl, kq_field, fun s O G z k D h => by
  have := (Val.count_val h.2.2.2.2.2.2.2.2).1
  simp only [constraints, List.length_append, List.length_map, List.length_range', List.length_cons, List.length_nil, List.length_ofFn, List.length_range]; omega,
  idle_misses, few_digits⟩

end Refine.GlazeSamples.Score.Rare

