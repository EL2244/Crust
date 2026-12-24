import Sylvanite.Spec.Lemmas.Math.Projection.Row
/-! # The masked modular projection lemma, for any certified `(t, c, μ)` -/

namespace Sylvanite.Math.Projection
open Real Finset

theorem theta_nonneg (t c v : ℝ) : 0 ≤ theta t c v := tsum_nonneg fun _ => (exp_pos _).le

/-- An integer congruent to `w` gives one term of `theta`. -/
theorem exp_le_theta_of_congr {q : ℕ} {t B : ℝ} (ht : 0 < t) (hB : 0 < B) (hq : 0 < q) {v w : ℤ}
    (h : (v : ZMod q) = w) : exp (-t * (v / B) ^ 2) ≤ theta t (q / B) (w / B) := by
  obtain ⟨j, hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub w v q).1 h.symm
  have hv : (v : ℝ) / B = w / B + j * (q / B) := by
    have : (v : ℝ) = w + q * j := by exact_mod_cast (by linarith : v = w + q * j)
    rw [this]; ring
  rw [hv]
  exact exp_le_theta ht (by positivity) _ j

/-- The projection lemma. Let `μ` bound the one-coordinate sums (`Good t c μ`). If the centred lift of `s` has norm at
least `B` and `q ≥ c B`, then for every mask `y` the vector `R s + y mod q` has norm at most `√x B` with probability
at most `exp (t x) μ ^ k` over a Bin_1 matrix `R` with `k` rows. -/
theorem projection_bound {κ ι Ω : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [Fintype Ω] {e : Ω → ℤ} (he : IsBin1 e) {t c μ : ℝ} (ht : 0 < t) (hc : 0 < c)
    (hG : Good t c μ) {q : ℕ} {B : ℝ} (hB : 0 < B) (hq : c * B ≤ q) (x : ℝ)
    (s : ι → ZMod q) (hs : B ^ 2 ≤ normSq s) (y : κ → ZMod q) :
    prob (fun ρ : κ → ι → Ω => (normSq (project e ρ s y) : ℝ) ≤ x * B ^ 2)
      ≤ exp (t * x) * μ ^ Fintype.card κ := by
  classical
  have hq0 : 0 < q := by
    have : (0 : ℝ) < q := lt_of_lt_of_le (by positivity) hq
    exact_mod_cast this
  have : NeZero q := ⟨hq0.ne'⟩
  set σ : ι → ℝ := fun j => ((s j).valMinAbs : ℝ) / B with hσ
  set N : ℝ := (Fintype.card Ω : ℝ) ^ Fintype.card ι with hN
  have hN0 : 0 < N := pow_pos (by exact_mod_cast he.card_pos) _
  set g : κ → (ι → Ω) → ℝ :=
    fun i r => theta t (q / B) (∑ j, e (r j) * σ j + ((y i).valMinAbs : ℝ) / B) with hg
  have hrow : ∀ i, ∑ r, g i r ≤ N * μ := fun i => by
    refine row_bound he ht hc hG ((le_div_iff₀ hB).2 hq) σ ?_ (fun j => ?_) _
    · simp only [hσ, div_pow, ← sum_div]
      rw [le_div_iff₀ (by positivity), one_mul]
      simpa [normSq] using hs
    · have h := ZMod.natAbs_valMinAbs_le (s j)
      have h2 : |(s j).valMinAbs| * 2 ≤ q := by rw [Int.abs_eq_natAbs]; omega
      have h3 : |((s j).valMinAbs : ℝ)| * 2 ≤ q := by exact_mod_cast h2
      simp only [hσ]
      rw [abs_div, abs_of_pos hB, div_right_comm]
      exact div_le_div_of_nonneg_right (by linarith) hB.le
  have hpt : ∀ ρ : κ → ι → Ω, (normSq (project e ρ s y) : ℝ) ≤ x * B ^ 2 →
      1 ≤ exp (t * x) * ∏ i, g i (ρ i) := by
    intro ρ h
    have h1 : ∀ i, exp (-t * (((project e ρ s y i).valMinAbs : ℝ) / B) ^ 2) ≤ g i (ρ i) := by
      intro i
      have := exp_le_theta_of_congr (q := q) ht hB hq0 (v := (project e ρ s y i).valMinAbs)
        (w := ∑ j, e (ρ i j) * (s j).valMinAbs + (y i).valMinAbs) (by simp [project])
      convert this using 1
      simp only [hg, hσ]; congr 1; push_cast; rw [add_div, sum_div]; congr 1
      exact sum_congr rfl fun j _ => by ring
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (prod_le_prod₀ (fun i _ => (exp_pos _).le) fun i _ => h1 i) (exp_pos _).le)
    rw [← exp_sum, ← exp_add, one_le_exp_iff, ← mul_sum]
    simp only [div_pow, ← sum_div]
    have h2 : (∑ i, ((project e ρ s y i).valMinAbs : ℝ) ^ 2) / B ^ 2 ≤ x := by
      rw [div_le_iff₀ (by positivity)]; simpa [normSq] using h
    nlinarith
  have hcard : (Fintype.card (κ → ι → Ω) : ℝ) = N ^ Fintype.card κ := by simp [hN]
  unfold prob
  rw [hcard, div_le_iff₀ (by positivity)]
  calc _ = ∑ ρ ∈ univ.filter (fun ρ : κ → ι → Ω => (normSq (project e ρ s y) : ℝ) ≤ x * B ^ 2),
        (1 : ℝ) := by simp
    _ ≤ ∑ ρ : κ → ι → Ω, exp (t * x) * ∏ i, g i (ρ i) := by
        refine (sum_le_sum fun ρ h => hpt ρ (mem_filter.1 h).2).trans
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun ρ _ _ => ?_)
        exact mul_nonneg (exp_pos _).le (prod_nonneg fun i _ => theta_nonneg _ _ _)
    _ = exp (t * x) * ∏ i, ∑ r, g i r := by
        rw [← mul_sum, prod_univ_sum, Fintype.piFinset_univ]
    _ ≤ exp (t * x) * ∏ _i : κ, N * μ := by
        refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _ => ?_) fun i _ => hrow i)
          (exp_pos _).le
        exact sum_nonneg fun r _ => theta_nonneg _ _ _
    _ = _ := by rw [prod_const, card_univ, mul_pow]; ring

end Sylvanite.Math.Projection
