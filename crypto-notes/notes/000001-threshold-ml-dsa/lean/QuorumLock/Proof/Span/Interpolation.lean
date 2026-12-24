import Mathlib
/-! # Relations among powers of distinct points -/
open Polynomial Lagrange Finset

namespace QuorumLock.Interp
variable {F : Type*} [Field F] {ι : Type*} [DecidableEq ι]

lemma coeff_basis {s : Finset ι} {v : ι → F} {i : ι} (hi : i ∈ s) :
    (Lagrange.basis s v i).coeff (s.card - 1) = nodalWeight s v i := by
  rw [basis_eq_prod_sub_inv_mul_nodal_div hi, ← nodal_erase_eq_nodal_div hi, coeff_C_mul]
  have hm : (nodal (s.erase i) v).Monic := nodal_monic
  have hd : (nodal (s.erase i) v).natDegree = s.card - 1 := by
    rw [natDegree_nodal, card_erase_of_mem hi]
  rw [← hd, hm.coeff_natDegree, mul_one]

lemma sum_weight {s : Finset ι} {v : ι → F} (hv : Set.InjOn v s) (R : F[X])
    (hR : R.degree < s.card) :
    ∑ j ∈ s, nodalWeight s v j * R.eval (v j) = R.coeff (s.card - 1) := by
  conv_rhs => rw [eq_interpolate hv hR, interpolate_apply, finsetSum_coeff]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [coeff_C_mul, coeff_basis hj, mul_comm]

lemma deg_mul_X_pow_lt {P : F[X]} {N m : ℕ} (h : P.degree < ↑(N - m)) (hm : m ≤ N) :
    (P * X ^ m).degree < ↑N := by
  rw [degree_lt_iff_coeff_zero] at h ⊢
  intro k hk
  rw [coeff_mul_X_pow']
  split_ifs with h2
  · exact h _ (by omega)
  · rfl

theorem dual_rs {s : Finset ι} {v : ι → F} (hv : Set.InjOn v s) {D : ℕ} (hD : D ≤ s.card)
    (lam : ι → F) :
    (∀ i < D, ∑ j ∈ s, lam j * v j ^ i = 0) ↔
      ∃ P : F[X], P.degree < ↑(s.card - D) ∧ ∀ j ∈ s, lam j = nodalWeight s v j * P.eval (v j) := by
  constructor
  · intro h
    set P := interpolate s v (fun j => lam j / nodalWeight s v j) with hP
    have hev : ∀ j ∈ s, P.eval (v j) = lam j / nodalWeight s v j := fun j hj =>
      eval_interpolate_at_node _ hv hj
    refine ⟨P, ?_, fun j hj => ?_⟩
    · have key : ∀ m, m ≤ D → P.degree < ↑(s.card - m) := by
        intro m
        induction m with
        | zero =>
          intro _
          show P.degree < ((s.card - 0 : ℕ) : WithBot ℕ)
          rw [Nat.sub_zero]; exact degree_interpolate_lt _ hv
        | succ m ih =>
          intro hm
          have h1 := ih (by omega)
          have hlt := deg_mul_X_pow_lt h1 (by omega)
          have hs := sum_weight hv (P * X ^ m) hlt
          have hsum : ∑ j ∈ s, nodalWeight s v j * (P * X ^ m).eval (v j) = 0 := by
            rw [← h m (by omega)]
            refine Finset.sum_congr rfl (fun j hj => ?_)
            rw [eval_mul, eval_pow, eval_X, hev j hj]
            have := nodalWeight_ne_zero hv hj
            field_simp
          have hc : P.coeff (s.card - 1 - m) = 0 := by
            have e : s.card - 1 = (s.card - 1 - m) + m := by omega
            rw [hsum, e, coeff_mul_X_pow] at hs
            exact hs.symm
          rw [degree_lt_iff_coeff_zero] at h1 ⊢
          intro k hk
          rcases Nat.eq_or_lt_of_le hk with he | hl
          · rw [← he]; convert hc using 2; omega
          · exact h1 k (by omega)
      exact key D le_rfl
    · rw [hev j hj]; have := nodalWeight_ne_zero hv hj; field_simp
  · rintro ⟨P, hPd, hl⟩ i hi
    have hlt := deg_mul_X_pow_lt (N := s.card) (m := i)
      (lt_of_lt_of_le hPd (by exact_mod_cast (show s.card - D ≤ s.card - i by omega))) (by omega)
    have hs := sum_weight hv (P * X ^ i) hlt
    have hc : (P * X ^ i).coeff (s.card - 1) = 0 := by
      have e : s.card - 1 = (s.card - 1 - i) + i := by omega
      rw [e, coeff_mul_X_pow]
      rw [degree_lt_iff_coeff_zero] at hPd
      exact hPd _ (by omega)
    rw [hc] at hs
    rw [← hs]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [hl j hj, eval_mul, eval_pow, eval_X]; ring

theorem bad_relation {G : Type*} {K : ℕ} {s : Finset ι} {v : ι → F} (hv : Set.InjOn v s) {D : ℕ}
    (hD : D ≤ s.card) (grp : ι → G) (h : Fin K → G → F) (lam : ι → F)
    (h0 : ∀ i < D, ∑ j ∈ s, lam j * v j ^ i = 0)
    (hk : ∀ k, ∀ i < D, ∑ j ∈ s, (lam j * h k (grp j)) * v j ^ i = 0) :
    ∃ P : F[X], P.degree < ↑(s.card - D) ∧ (∀ j ∈ s, lam j = nodalWeight s v j * P.eval (v j)) ∧
      ∀ k, ∃ Pk : F[X], Pk.degree < ↑(s.card - D) ∧
        ∀ j ∈ s, Pk.eval (v j) = h k (grp j) * P.eval (v j) := by
  obtain ⟨P, hP, hl⟩ := (dual_rs hv hD lam).1 h0
  refine ⟨P, hP, hl, fun k => ?_⟩
  obtain ⟨Pk, hPk, hlk⟩ := (dual_rs hv hD (fun j => lam j * h k (grp j))).1 (hk k)
  refine ⟨Pk, hPk, fun j hj => ?_⟩
  have hw := nodalWeight_ne_zero hv hj
  have e1 := hlk j hj
  rw [hl j hj] at e1
  apply mul_left_cancel₀ hw
  rw [← e1]; ring

theorem vandermonde_indep {Z : Finset ι} {v : ι → F} (hv : Set.InjOn v Z) {D : ℕ}
    (hZ : Z.card ≤ D) (mu : ι → F) (h : ∀ i < D, ∑ j ∈ Z, mu j * v j ^ i = 0) :
    ∀ j ∈ Z, mu j = 0 := by
  obtain ⟨P, hP, hl⟩ := (dual_rs hv le_rfl mu).1 (fun i hi => h i (by omega))
  have : P = 0 := by
    rw [degree_lt_iff_coeff_zero] at hP
    exact Polynomial.ext fun m => by rw [coeff_zero]; exact hP m (by omega)
  intro j hj; rw [hl j hj, this]; simp

end QuorumLock.Interp
