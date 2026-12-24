import Refine.Freshet.Proof.DecodeMath
/-! # Newton's form of the polynomial through given points -/
noncomputable section
namespace Refine.Freshet
open Common Spec Classical Polynomial
variable (v y : ℕ → Fq)

/-- The divided difference on the points a to a + l. -/
def divided : ℕ → ℕ → Fq
  | 0, a => y a
  | l + 1, a => (divided l (a + 1) - divided l a) * (v (a + l + 1) - v a)⁻¹
/-- The polynomial through the points a to a + l, by Neville's rule. -/
def neville : ℕ → ℕ → Fq[X]
  | 0, a => C (y a)
  | l + 1, a => ((X - C (v a)) * neville l (a + 1) - (X - C (v (a + l + 1))) * neville l a) * C (v (a + l + 1) - v a)⁻¹
/-- The first k terms of Newton's form. -/
def newton (k : ℕ) : Fq[X] := ∑ j ∈ Finset.range k, C (divided v y j 0) * Lagrange.nodal (Finset.range j) v

theorem neville_coeff : ∀ l a, (neville v y l a).coeff l = divided v y l a ∧ ∀ m, l < m → (neville v y l a).coeff m = 0
  | 0, a => ⟨by simp [neville, divided], fun m hm => by rw [neville, coeff_C, if_neg (by omega)]⟩
  | l + 1, a => by
    obtain ⟨a1, a2⟩ := neville_coeff l a
    obtain ⟨b1, b2⟩ := neville_coeff l (a + 1)
    refine ⟨?_, fun m hm => ?_⟩
    · rw [neville, divided, coeff_mul_C, coeff_sub, coeff_X_sub_C_mul, coeff_X_sub_C_mul, a1, b1, a2 _ (by omega), b2 _ (by omega)]
      ring
    · obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
      rw [neville, coeff_mul_C, coeff_sub, coeff_X_sub_C_mul, coeff_X_sub_C_mul, a2 m (by omega), b2 m (by omega),
        a2 _ (by omega), b2 _ (by omega)]
      ring

variable {v} {n : ℕ} (inj : Set.InjOn v (Finset.range n))
include inj
theorem neville_eval : ∀ l a j, a + l < n → a ≤ j → j ≤ a + l → (neville v y l a).eval (v j) = y j
  | 0, a, j, _, h1, h2 => by rw [neville, eval_C, show j = a by omega]
  | l + 1, a, j, h, h1, h2 => by
    have ne : v (a + l + 1) - v a ≠ 0 := sub_ne_zero.2 fun e => by
      have := inj (by simp; omega) (by simp; omega) e
      omega
    rw [neville]
    simp only [eval_mul, eval_sub, eval_X, eval_C]
    rw [mul_inv_eq_iff_eq_mul₀ ne]
    rcases h1.eq_or_lt with rfl | c
    · rw [neville_eval l a a (by omega) le_rfl (by omega)]; ring
    rw [neville_eval l (a + 1) j (by omega) c (by omega)]
    rcases h2.eq_or_lt with rfl | d
    · rw [← add_assoc]; ring
    · rw [neville_eval l a j (by omega) h1 (by omega)]; ring

theorem newton_fits : ∀ k ≤ n, (newton v y k).degree < k ∧ ∀ j < k, (newton v y k).eval (v j) = y j
  | 0, _ => by simp [newton]
  | k + 1, h => by
    obtain ⟨d, e⟩ := newton_fits k (by omega)
    obtain ⟨c1, c2⟩ := neville_coeff v y k 0
    rw [degree_lt_iff_coeff_zero] at d
    have top : (Lagrange.nodal (Finset.range k) v).natDegree = k := by simp [Lagrange.natDegree_nodal]
    have same : newton v y (k + 1) = neville v y k 0 := by
      rw [newton, Finset.sum_range_succ, ← newton]
      refine eq_of_degree_sub_lt_of_eval_index_eq (Finset.range k) (inj.mono (by simp; omega)) ?_ fun j hj => ?_
      · rw [Finset.card_range, degree_lt_iff_coeff_zero]
        intro m hm
        rw [coeff_sub, coeff_add, coeff_C_mul, d m hm]
        rcases hm.eq_or_lt with rfl | c
        · have : (Lagrange.nodal (Finset.range k) v).coeff k = 1 := by
            conv_lhs => enter [2]; rw [← top]
            exact Lagrange.nodal_monic
          rw [this, c1]; ring
        · rw [c2 m c, coeff_eq_zero_of_natDegree_lt (by omega)]; ring
      · have := Finset.mem_range.1 hj
        rw [eval_add, eval_mul, Lagrange.eval_nodal_at_node hj, e j this,
          neville_eval y inj k 0 j (by omega) (by omega) (by omega)]
        ring
    rw [same]
    exact ⟨(degree_lt_iff_coeff_zero _ _).2 c2, fun j hj => neville_eval y inj k 0 j (by omega) (by omega) (by omega)⟩

theorem newton_eq : newton v y n = Lagrange.interpolate (Finset.range n) v y :=
  Lagrange.eq_interpolate_of_eval_eq y inj (by simpa using (newton_fits y inj n le_rfl).1)
    fun i hi => (newton_fits y inj n le_rfl).2 i (Finset.mem_range.1 hi)

end Refine.Freshet
