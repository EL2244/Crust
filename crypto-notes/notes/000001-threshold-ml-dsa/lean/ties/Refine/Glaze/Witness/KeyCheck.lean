import Refine.Glaze.Proof.KeyCheck.Model
/-! # The element 1 -/
noncomputable section
namespace Refine.Glaze.KeyCheck
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze Classical Finset Matrix
open Fips204 (R)
open Mldsa (intProduct)
open _root_.Glaze _root_.Glaze.Proof
open Nonce (adjoint get_fin ofFn_get sq_range)

theorem one_get (i : Fin 256) : (selfAdjoint [1])[i] = if i = 0 then 1 else 0 := by
  rw [selfAdjoint, Fin.getElem_fin, Vector.getElem_ofFn]
  have none (j : ℕ) (h : 1 ≤ j) : ([1] : List ℤ)[j]! = 0 := getElem!_neg _ _ (by rw [List.length_singleton]; omega)
  by_cases c : i = 0
  · subst c; rfl
  · have : i.val ≠ 0 := fun e => c (Fin.ext e)
    have := i.isLt
    rw [if_neg c]
    dsimp only
    split_ifs
    · exact none _ (by omega)
    · rfl
    · rw [none _ (by omega), neg_zero]
theorem one_value (j : Fin 256) : value (Nonce.real (selfAdjoint [1]) 1) j = 1 := by
  rw [value, sum_eq_single 0 (fun k _ hk => by rw [Nonce.real, one_get, if_neg hk]; simp) (fun h => (h (mem_univ _)).elim),
    Nonce.real, one_get]
  simp

end Refine.Glaze.KeyCheck
