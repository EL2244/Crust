import Sylvanite.Spec.Lemmas.Math.Nizk.TailBAlg
import Sylvanite.Proof.Math.Nizk.Defs
/-! Algebra of tail B: the roots `ω` of `X^k + 1` and sums over `Ω`. -/
open Polynomial
set_option linter.unusedSectionVars false
namespace Sylvanite.Nizk.TailB
variable {F St X Con Grp : Type} [Field F] [DecidableEq F] [Fintype Con]
  [Fintype Grp] {m k l η nz ρ nb dq : ℕ} (T : TailB F St X Con Grp m k l η nz ρ nb dq)

theorem nodal_eq (h : Function.Injective T.ω) (hω : ∀ c, T.ω c ^ k = -1) (hk : 0 < k) :
    Lagrange.nodal Finset.univ T.ω = Polynomial.X ^ k + 1 := by
  have hm : (Polynomial.X ^ k + 1 : F[X]).Monic := by
    simpa using monic_X_pow_add_C (1 : F) hk.ne'
  have hd : (Polynomial.X ^ k + 1 : F[X]).degree = k := by
    simpa using degree_X_pow_add_C hk (1 : F)
  refine eq_of_degree_le_of_eval_index_eq (v := T.ω) Finset.univ h.injOn (by simp) ?_ ?_ ?_
  · simp [hd]
  · rw [hm, Lagrange.nodal_monic]
  · intro i _
    simp [Lagrange.eval_nodal_at_node, hω]

/-- Power sums of the roots of `X^k + 1` vanish for exponents strictly between 0 and `k`. -/
theorem sum_pow_eq_zero (h : Function.Injective T.ω) (hω : ∀ c, T.ω c ^ k = -1) {n : ℕ}
    (h0 : 0 < n) (hn : n < k) : ∑ c, T.ω c ^ n = 0 := by
  classical
  have hk : 0 < k := by omega
  have hne (c) : T.ω c ≠ 0 := fun e => by simpa [e, hk.ne'] using hω c
  -- some ratio `ζ` of two roots has `ζ^n ≠ 1`, and multiplying by it permutes the roots
  obtain ⟨c₀⟩ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hex : ∃ c, T.ω c ^ n ≠ T.ω c₀ ^ n := by
    by_contra! hc
    have := eq_zero_of_natDegree_lt_card_of_eval_eq_zero (Polynomial.X ^ n - C (T.ω c₀ ^ n)) h
      (fun c => by simp [hc]) (by rw [natDegree_X_pow_sub_C]; simpa using hn)
    exact X_pow_sub_C_ne_zero h0 _ this
  obtain ⟨c₁, hc₁⟩ := hex
  have hroot (y : F) (hy : y ^ k = -1) : ∃ c, T.ω c = y := by
    have := congrArg (eval y) (T.nodal_eq h hω hk)
    simp only [Lagrange.eval_nodal, eval_add, eval_pow, eval_X, eval_one, hy, neg_add_cancel,
      Finset.prod_eq_zero_iff, sub_eq_zero] at this
    obtain ⟨c, _, hc⟩ := this
    exact ⟨c, hc.symm⟩
  set ζ := T.ω c₁ / T.ω c₀
  have hζ0 : ζ ≠ 0 := div_ne_zero (hne _) (hne _)
  have hζ : ζ ^ k = 1 := by simp [ζ, div_pow, hω]
  choose σ hσ using fun c => hroot (ζ * T.ω c) (by rw [mul_pow, hζ, hω, one_mul])
  have hinj : Function.Injective σ := fun a b e =>
    h (mul_left_cancel₀ hζ0 (by rw [← hσ, ← hσ, e]))
  have e := (Finite.injective_iff_bijective.1 hinj).sum_comp fun c => T.ω c ^ n
  simp only [hσ, mul_pow, ← Finset.mul_sum] at e
  have hz : ζ ^ n ≠ 1 := fun e => hc₁ (by
    rwa [div_pow, div_eq_one_iff_eq (pow_ne_zero _ (hne _))] at e)
  by_contra hs
  exact hz (mul_right_cancel₀ hs (by rw [e, one_mul]))

/-- `∑_Ω p = k ∑_i (-1)^i p[i k]`, for any range `M` that covers the degree. -/
theorem sumΩ_eq (h : Function.Injective T.ω) (hω : ∀ c, T.ω c ^ k = -1) (hk : 0 < k) (p : F[X])
    (M : ℕ) (hM : p.natDegree < M * k) :
    T.sumΩ p = k * ∑ i ∈ Finset.range M, (-1) ^ i * p.coeff (i * k) := by
  simp only [sumΩ, eval_eq_sum_range' hM]
  rw [Finset.sum_comm, Finset.mul_sum]
  clear hM
  induction M with
  | zero => simp
  | succ M ih =>
    rw [add_mul, one_mul, Finset.sum_range_add, ih, Finset.sum_range_succ, add_right_inj,
      Finset.sum_eq_single_of_mem 0 (by simpa)]
    · simp only [add_zero, pow_mul', hω, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      ring
    · intro j hj hj0
      simp only [pow_add, pow_mul', hω, ← Finset.mul_sum]
      rw [T.sum_pow_eq_zero h hω (by omega) (by simpa using hj)]
      simp

end Sylvanite.Nizk.TailB
