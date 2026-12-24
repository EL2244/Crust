import IncrementalProofs.RowChainRule
/-! The u that is best on 4 ln|U|/δ² coin strings loses at most δ in the mean. -/
open Classical
namespace IncrementalProofs
open Law Real
theorem search_loss {U C : Type} [Fintype U] [Nonempty U] [Fintype C] (β : Law C) (φ : U → C → ℝ)
    (h0 : ∀ u c, 0 ≤ φ u c) (h1 : ∀ u c, φ u c ≤ 1) {N : ℕ} {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hN0 : 0 < N)
    (hN : 4 * log (Fintype.card U) ≤ N * δ ^ 2) (sel : (Fin N → C) → U)
    (hs : ∀ σ u, ∑ i, φ u (σ i) ≤ ∑ i, φ (sel σ) (σ i)) (u0 : U) :
    ∑ c, β.w c * φ u0 c - δ ≤ ∑ σ, (β.iid N).w σ * ∑ c, β.w c * φ (sel σ) c := by
  obtain ⟨m, hm⟩ : ∃ m : U → ℝ, ∀ u, m u = ∑ c, β.w c * φ u c := ⟨_, fun _ => rfl⟩
  simp only [← hm]
  have N0 : (0:ℝ) < N := by exact_mod_cast hN0
  have U0 : (0:ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  have m0 : ∀ u, 0 ≤ m u := fun u => hm u ▸ Finset.sum_nonneg fun c _ => mul_nonneg (β.nn c) (h0 u c)
  have m1 : ∀ u, m u ≤ 1 := fun u => hm u ▸ β.one ▸
    Finset.sum_le_sum fun c _ => mul_le_of_le_one_right (β.nn c) (h1 u c)
  have mgf : ∀ u, ∑ c, β.w c * exp (δ / 2 * (φ u c - m u)) ≤ exp (δ ^ 2 / 4) := fun u => by
    calc _ ≤ ∑ c, β.w c * ((1 + δ ^ 2 / 4 - δ / 2 * m u) + δ / 2 * φ u c) :=
          Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (β.nn c)
      _ = δ ^ 2 / 4 + 1 := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, β.one, mul_left_comm _ (δ / 2),
            ← Finset.mul_sum, ← hm]; ring
      _ ≤ _ := add_one_le_exp _
    have a : (φ u c - m u) ^ 2 ≤ 1 := by nlinarith [h0 u c, h1 u c, m0 u, m1 u]
    have b : (δ / 2 * (φ u c - m u)) ^ 2 ≤ δ ^ 2 / 4 := by nlinarith [sq_nonneg δ]
    have := (abs_le.1 (abs_exp_sub_one_sub_id_le (x := δ / 2 * (φ u c - m u))
      ((sq_le_one_iff_abs_le_one _).1 (by nlinarith)))).2
    linarith
  have mgfN : ∀ u, ∑ σ, (β.iid N).w σ * exp (δ / 2 * (∑ i, φ u (σ i) - N * m u)) ≤ exp (N * (δ ^ 2 / 4)) := by
    intro u
    have := Fintype.prod_sum fun (_ : Fin N) c => β.w c * exp (δ / 2 * (φ u c - m u))
    simp only [Finset.prod_mul_distrib, ← exp_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.prod_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    rw [exp_nat_mul]
    exact this.ge.trans (pow_le_pow_left₀
      (Finset.sum_nonneg fun c _ => mul_nonneg (β.nn c) (exp_pos _).le) (mgf u) N)
  have mean : ∑ σ, (β.iid N).w σ * ∑ i, φ u0 (σ i) = N * m u0 := by
    simp only [Finset.mul_sum]; rw [Finset.sum_comm]
    rw [iid_eq, Finset.sum_congr rfl fun i _ => ((push_eval (fun _ : Fin N => β) i).sum (φ u0)).trans (hm u0).symm]
    simp
  obtain ⟨k, hk⟩ : ∃ k, k = log (Fintype.card U) + N * (δ ^ 2 / 4) := ⟨_, rfl⟩
  have pt : ∀ σ, δ / 2 * ∑ i, φ u0 (σ i) - δ / 2 * N * m (sel σ)
      ≤ (k - 1) + exp (-k) * ∑ u, exp (δ / 2 * (∑ i, φ u (σ i) - N * m u)) := fun σ => by
    have a := add_one_le_exp (-k + δ / 2 * (∑ i, φ (sel σ) (σ i) - N * m (sel σ)))
    have b := mul_le_mul_of_nonneg_left (Finset.single_le_sum
      (f := fun u => exp (δ / 2 * (∑ i, φ u (σ i) - N * m u))) (fun _ _ => (exp_pos _).le)
      (Finset.mem_univ (sel σ))) (exp_pos (-k)).le
    rw [exp_add] at a
    nlinarith [hs σ u0]
  have s := Finset.sum_le_sum (s := Finset.univ) fun σ _ => mul_le_mul_of_nonneg_left (pt σ) ((β.iid N).nn σ)
  have t : ∑ σ, (β.iid N).w σ * ∑ u, exp (δ / 2 * (∑ i, φ u (σ i) - N * m u)) ≤ exp k := by
    simp only [Finset.mul_sum _ (fun u => exp _)]
    rw [Finset.sum_comm, hk, exp_add, exp_log U0]
    simpa using Finset.sum_le_sum (s := Finset.univ) fun u _ => mgfN u
  have t2 := mul_le_mul_of_nonneg_left t (exp_pos (-k)).le
  rw [← exp_add, neg_add_cancel, exp_zero] at t2
  have l : ∀ σ, (β.iid N).w σ * (δ / 2 * ∑ i, φ u0 (σ i) - δ / 2 * N * m (sel σ))
      = δ / 2 * ((β.iid N).w σ * ∑ i, φ u0 (σ i)) - δ / 2 * N * ((β.iid N).w σ * m (sel σ)) := fun _ => by ring
  simp only [l, mul_add, mul_left_comm _ (exp (-k)), Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, mean, (β.iid N).one] at s
  refine le_of_mul_le_mul_left ?_ (show 0 < δ / 2 * N by positivity)
  linarith
#print axioms search_loss
end IncrementalProofs
