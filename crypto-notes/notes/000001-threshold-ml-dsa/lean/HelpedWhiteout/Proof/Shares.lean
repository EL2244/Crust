import HelpedWhiteout.Statement.Sums
import Common.Tools.Mean
/-! # Shares rebuild the key, and few shares hide it -/
noncomputable section
namespace HelpedWhiteout
open Common Classical Finset Function Polynomial
variable {G : Setting}

theorem node_injective (h : G.N < G.p) : Injective (node (G := G)) := fun i j e => by
  have := (ZMod.natCast_eq_natCast_iff' ..).1 e
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  exact Fin.ext (by omega)
theorem node_ne_zero (h : G.N < G.p) (i : Party G) : node i ≠ 0 := fun e =>
  absurd (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff ..).1 e)) (by omega)
theorem lagrange_eq (S : Finset (Party G)) (i : Party G) : lagrange S i = (Lagrange.basis S node i).eval 0 := by
  rw [lagrange, Lagrange.basis, eval_prod]
  refine prod_congr rfl fun j _ => ?_
  simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, zero_sub]
  rw [← neg_sub (node j), inv_neg, neg_mul_neg, div_eq_inv_mul]
/-- The weights read a power of degree under the size of the set at 0. -/
theorem lagrange_pow (h : G.N < G.p) (S : Finset (Party G)) {k : ℕ} (hk : k < #S) : ∑ i ∈ S, lagrange S i * node i ^ k = 0 ^ k := by
  have e := congrArg (Polynomial.eval 0) (Lagrange.eq_interpolate (s := S) (v := node) (f := (X ^ k : (ZMod G.p)[X]))
    (node_injective h).injOn (by rw [degree_X_pow]; exact_mod_cast hk))
  rw [Lagrange.interpolate_apply, eval_finsetSum] at e
  simp only [eval_pow, eval_X, eval_mul, eval_C] at e
  exact (sum_congr rfl fun i _ => by rw [lagrange_eq, mul_comm]).trans e.symm
theorem rebuilds : Rebuilds := fun G h hT s a S hS => by
  simp only [shares, smul_add, smul_sum, sum_add_distrib, smul_smul]
  have one := lagrange_pow h S (k := 0) (by omega)
  simp only [pow_zero, mul_one] at one
  rw [← sum_smul, one, one_smul, sum_comm, sum_eq_zero, add_zero]
  intro k _
  rw [← sum_smul, lagrange_pow h S (by omega), zero_pow (by omega), zero_smul]
/-- Some coefficients add any values to the shares of fewer than `T` parties. -/
theorem shares_onto (h : G.N < G.p) {C : Finset (Party G)} (hC : #C < G.T) (v : Party G → Share G) :
    ∃ a : Fin (G.T - 1) → Share G, ∀ j ∈ C, ∑ k, node j ^ (k.val + 1) • a k = v j := by
  have inj := (node_injective h).injOn (s := C)
  refine ⟨fun k => ∑ i ∈ C, ((Lagrange.basis C node i).coeff k.val * (node i)⁻¹) • v i, fun j hj => ?_⟩
  have key : ∀ i ∈ C, ∑ k : Fin (G.T - 1), node j ^ (k.val + 1) * ((Lagrange.basis C node i).coeff k.val * (node i)⁻¹) =
      if i = j then 1 else 0 := fun i hi => by
    have deg : (Lagrange.basis C node i).natDegree < G.T - 1 := by
      have := card_pos.2 ⟨i, hi⟩
      rw [Lagrange.natDegree_basis inj hi]; omega
    have e := eval_eq_sum_range' deg (node j)
    rw [sum_range] at e
    trans node j * (node i)⁻¹ * (Lagrange.basis C node i).eval (node j)
    · rw [e, mul_sum]; exact sum_congr rfl fun k _ => by ring
    split_ifs with c
    · rw [← c, Lagrange.eval_basis_self inj hi, mul_one, mul_inv_cancel₀ (node_ne_zero h i)]
    · rw [Lagrange.eval_basis_of_ne c hj, mul_zero]
  simp only [smul_sum, smul_smul]
  rw [sum_comm, sum_congr rfl fun i hi => by rw [← sum_smul, key i hi]]
  simp [hj]
theorem hides : Hides := fun G h C hC s => ext_mean fun g => by
  let cut (v : Party G → Share G) : Party G → Share G := fun i => if i ∈ C then v i else 0
  have shift (v : Party G → Share G) : mean (unif _) (fun a => g (cut (shares s a))) =
      mean (unif _) fun a => g (cut (shares s a + v)) := by
    obtain ⟨b, hb⟩ := shares_onto h hC v
    rw [← mean_unif_equiv (Equiv.addRight b)]
    refine congrArg _ (funext fun a => congrArg g (funext fun i => ?_))
    by_cases c : i ∈ C
    · simp only [cut, if_pos c, shares, Equiv.coe_addRight, Pi.add_apply, smul_add, sum_add_distrib, hb i c, add_assoc]
    · simp only [cut, if_neg c]
  rw [mean_map', mean_map']
  refine (mean_const (unif (Party G → Share G)) _).symm.trans ((mean_congr _ fun v _ => shift v).trans ?_)
  rw [mean_comm]
  exact (mean_congr _ fun a _ => mean_unif_equiv (Equiv.addLeft (shares s a)) fun v => g (cut v)).trans (mean_const _ _)
end HelpedWhiteout
