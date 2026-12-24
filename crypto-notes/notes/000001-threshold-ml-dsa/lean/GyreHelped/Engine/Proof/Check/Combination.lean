import GyreHelped.Engine.Proof.Check.Field
/-! # A random combination finds a nonzero value

Read through a linear functional, `mask + ∑_u δ^(u+1) R_u` is a polynomial of degree at most `n` in `δ` over the field of
coins. Its constant term is the functional on the mask and its other coefficients are the functional on the values, so it is
nonzero and has at most `n` roots. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial
set_option linter.constructorNameAsVariable false

/-- The coins at which a nonzero polynomial over the field of coins vanishes number at most its degree. -/
theorem card_roots_ext {P : F16[X]} (hP : P ≠ 0) : #{δ : Ext Fq | P.eval δ.ev = 0} ≤ P.natDegree := by
  refine le_trans ?_ ((Multiset.toFinset_card_le _).trans (card_roots' P))
  refine card_le_card_of_injOn Ext.ev (fun δ hδ => ?_) Ext.ev_injective.injOn
  simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hδ
  simp only [mem_coe, Multiset.mem_toFinset, mem_roots hP, IsRoot.def]
  exact hδ

section
variable {V : Type} [AddCommGroup V] [Module Fq V] (L : V →ₗ[Fq] Fq) (mask : Ext V) (R : ℕ → V) (n : ℕ)
/-- The combination read through the functional, as a polynomial in the coin. -/
def combPoly : F16[X] :=
  C (Ext.ev fun k => L (mask k)) + ∑ u ∈ range n, C (algebraMap Fq F16 (L (R u))) * X ^ (u + 1)
theorem combPoly_eval (δ : Ext Fq) : (combPoly L mask R n).eval δ.ev = Ext.ev fun k => L (combine mask R n δ k) := by
  have e : (fun k => L (combine mask R n δ k)) =
      (fun k => L (mask k)) + ∑ u ∈ range n, (δ.pow (u + 1)).scale (L (R u)) := by
    funext k
    simp only [combine, Pi.add_apply, Finset.sum_apply, Ext.scale, map_add, map_sum, map_smul]
  rw [e, Ext.ev_add, Ext.ev_sum]
  simp only [combPoly, eval_add, eval_C, eval_finsetSum, eval_mul, eval_pow, eval_X, Ext.ev_scale, Ext.ev_pow]
  congr 1
  exact sum_congr rfl fun _ _ => mul_comm _ _
theorem combPoly_natDegree : (combPoly L mask R n).natDegree ≤ n := by
  refine (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_sum_le_of_forall_le _ _ fun u hu => ?_))
  exact (natDegree_C_mul_X_pow_le _ _).trans (by have := mem_range.1 hu; omega)
theorem combPoly_coeff_zero : (combPoly L mask R n).coeff 0 = Ext.ev fun k => L (mask k) := by
  simp [combPoly, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
theorem combPoly_coeff_succ {u : ℕ} (hu : u < n) : (combPoly L mask R n).coeff (u + 1) = algebraMap Fq F16 (L (R u)) := by
  simp only [combPoly, coeff_add, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_C_succ, zero_add]
  rw [sum_eq_single u (fun b _ hb => by rw [if_neg (by omega), mul_zero]) (fun h => (h (mem_range.2 hu)).elim)]
  simp
end

theorem Check.combination : Check.Combination := by
  intro V _ _ L mask R n h
  have hP : combPoly L mask R n ≠ 0 := by
    intro h0
    rcases h with ⟨u, hu, h⟩ | ⟨k, h⟩
    · have := combPoly_coeff_succ L mask R n hu
      rw [h0, coeff_zero] at this
      exact h ((algebraMap Fq F16).injective (by rw [← this, map_zero]))
    · have := combPoly_coeff_zero L mask R n
      rw [h0, coeff_zero] at this
      exact h (congrFun (Ext.ev_eq_zero this.symm) k)
  refine le_trans (card_le_card fun δ hδ => ?_) ((card_roots_ext hP).trans (combPoly_natDegree L mask R n))
  simp only [mem_filter, mem_univ, true_and] at hδ ⊢
  rw [combPoly_eval, show (fun k => L (combine mask R n δ k)) = 0 from funext hδ, Ext.ev_zero]
end GyreHelped.Engine
