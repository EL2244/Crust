import Common.Tools.RingSlots
/-!
# The ring K = F_q[Z]/(Z^16 - 10)

Its elements, their 16 coefficients, and the facts that join the two.
-/
noncomputable section
namespace Refine.StatelessKeygen
open Polynomial Common

/-- Z^16 - 10 over F_q. -/
def modulus : Fq[X] := X ^ 16 - C 10
theorem modulus_monic : modulus.Monic := monic_X_pow_sub_C _ (by norm_num)
theorem modulus_degree : modulus.natDegree = 16 := natDegree_X_pow_sub_C
/-- K. -/
abbrev K := AdjoinRoot modulus
instance : DecidableEq K := Classical.decEq _
/-- A value of F_q in K. -/
abbrev K.of (x : Fq) : K := AdjoinRoot.of modulus x
/-- The element whose coefficients are c 0 to c 15, lowest first. -/
def K.mk (c : ℕ → Fq) : K := ∑ i : Fin 16, K.of (c i) * AdjoinRoot.root modulus ^ i.val
/-- Coefficient i of an element. -/
def K.coeff (e : K) (i : ℕ) : Fq := (AdjoinRoot.modByMonicHom modulus_monic e).coeff i

theorem K.mk_eq (c : ℕ → Fq) : K.mk c = AdjoinRoot.mk modulus (∑ i : Fin 16, C (c i) * X ^ i.val) := by
  simp only [K.mk, map_sum, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
theorem K.mk_coeff (e : K) : K.mk e.coeff = e := by
  induction e using AdjoinRoot.induction_on with
  | ih p =>
    have d : (p %ₘ modulus).natDegree < 16 := modulus_degree ▸ natDegree_modByMonic_lt p modulus_monic fun h => by
      have := congrArg natDegree h; rw [modulus_degree] at this; simp at this
    have e : AdjoinRoot.mk modulus (p %ₘ modulus) = AdjoinRoot.mk modulus p := by
      rw [← AdjoinRoot.modByMonicHom_mk modulus_monic, AdjoinRoot.mk_leftInverse modulus_monic]
    rw [K.mk_eq]
    refine Eq.trans (congrArg _ ?_) e
    simp only [K.coeff, AdjoinRoot.modByMonicHom_mk]
    conv_rhs => rw [as_sum_range' _ 16 d]
    simp only [C_mul_X_pow_eq_monomial]
    exact Fin.sum_univ_eq_sum_range (fun i => monomial i ((p %ₘ modulus).coeff i)) 16
theorem K.coeff_mk (c : ℕ → Fq) (i : ℕ) (hi : i < 16) : (K.mk c).coeff i = c i := by
  have d : (∑ i : Fin 16, C (c i) * X ^ i.val : Fq[X]).degree < modulus.degree := by
    rw [degree_eq_natDegree modulus_monic.ne_zero, modulus_degree]; exact degree_sum_fin_lt fun i : Fin 16 => c i
  simp only [K.coeff, K.mk_eq, AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff modulus_monic).2 d, finsetSum_coeff,
    coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single ⟨i, hi⟩ (fun j _ h => if_neg fun e => h (Fin.ext e.symm)) (by simp), if_pos rfl]
theorem root_pow : AdjoinRoot.root modulus ^ 16 = K.of 10 := by
  have h : eval₂ (AdjoinRoot.of modulus) (AdjoinRoot.root modulus) (X ^ 16 - C 10) = 0 := AdjoinRoot.eval₂_root modulus
  rw [eval₂_sub, eval₂_X_pow, eval₂_C] at h
  exact sub_eq_zero.1 h

end Refine.StatelessKeygen
