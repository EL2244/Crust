import Graupel.Proof.Rejection.HermSpec

open Finset Matrix

namespace Mldsa.LawG

lemma h_zero' (x : ℝ) : h' 0 x = 1 := by simp [h', He']

lemma chaos_single {ι : Type} [Fintype ι] [DecidableEq ι] (d : ℕ → ℝ) (i : ι) (k : ℕ) (x : ι → ℝ) :
    chaos {i} k (dS d {i}) x = d k * h' k (x i) := by
  have hp : piAntidiag ({i} : Finset ι) k = {Pi.single i k} := by
    ext m
    simp only [mem_piAntidiag, sum_singleton, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      funext j
      by_cases hj : j = i
      · subst hj; simp [h1]
      · have : m j = 0 := by by_contra hc; exact hj (h2 j hc)
        simp [hj, this]
    · rintro rfl
      refine ⟨by simp, fun j hj => ?_⟩
      by_contra hc; simp [hc] at hj
  unfold chaos dS Hm
  rw [hp, sum_singleton, prod_singleton, Pi.single_eq_same, prod_eq_single i]
  · simp
  · intro j _ hj; simp [hj, h_zero']
  · simp

theorem herm_closed : HermSpec.Closed := by
  intro ι _ _ d U k y
  unfold FrK Pi rot Graupel.Rejection.Abstract.average
  simp only [powersetCard_one, sum_map, Function.Embedding.coeFn_mk, chaos_single]
  rw [← sum_div, sum_comm, ← mul_div_assoc, mul_sum]
  congr 1
  refine sum_congr rfl fun ε _ => ?_
  rw [mul_sum]

end Mldsa.LawG
