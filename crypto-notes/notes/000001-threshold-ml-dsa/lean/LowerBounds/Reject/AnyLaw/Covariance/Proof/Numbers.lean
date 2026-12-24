import LowerBounds.Reject.AnyLaw.Covariance.Proof.Line
/-! # One line for all hard pairs

At each number of parties, one line in a party's share of the variance bounds the mass of its envelope. Four ranges of the
second deviation cover the hard pairs. -/
noncomputable section
namespace LowerBounds.Reject.AnyLaw.Covariance
open MeasureTheory ProbabilityTheory Real Finset
open LowerBounds.Reject.Gauss (Vec phi level Hard)
open scoped ENNReal NNReal

theorem exp_neg_nat_bound (t : ℕ) : exp (-(t : ℝ)) ≤ 1 / 2.71828 ^ t := by
  rw [exp_neg, one_div]
  refine inv_anti₀ (by positivity) ?_
  rw [← mul_one (t : ℝ), exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (le_trans (by norm_num) exp_one_gt_d9.le) t

theorem tail_cut : tail 3.7 ≤ 0.000108 := by
  refine (tail_le (by norm_num)).trans ?_
  have h1 : 2.5066 ≤ √(2 * π) := le_sqrt_of_sq_le (by have := pi_gt_d6; norm_num at this ⊢; linarith)
  have h2 : exp (-(3.7 : ℝ) ^ 2 / 2) ≤ 1 / 2.71828 ^ 7 * 1.1677 := by
    rw [show -(3.7 : ℝ) ^ 2 / 2 = -((7 : ℕ) : ℝ) + 0.155 by norm_num, exp_add]
    refine mul_le_mul (exp_neg_nat_bound 7) ?_ (exp_pos _).le (by positivity)
    refine (Real.exp_bound' (x := 0.155) (by norm_num) (by norm_num) (n := 4) (by norm_num)).trans ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
  rw [Gauss.phi_eq, div_le_iff₀ (Gauss.level_pos (by norm_num))]
  calc (√(2 * π))⁻¹ * exp (-(3.7 : ℝ) ^ 2 / 2) ≤ (2.5066 : ℝ)⁻¹ * (1 / 2.71828 ^ 7 * 1.1677) := by gcongr
    _ ≤ _ := by unfold level; norm_num

theorem tail_ratio {K k₂ : ℝ} (hK : 1 ≤ K) (hK8 : K ≤ 8) (hk : 18.9 ≤ k₂) : tail (k₂ - K) / tail K ≤ 1 / 10 ^ 8 := by
  have hx : 10.9 ≤ k₂ - K := by linarith
  have h1 : tail (k₂ - K) ≤ phi (k₂ - K) / (K + 1 / K) := by
    refine (tail_le (by linarith)).trans (div_le_div_of_nonneg_left (Gauss.phi_pos _).le (by positivity) ?_)
    have : 1 / K ≤ 1 := (div_le_one (by linarith)).2 hK
    have : 0 ≤ (k₂ - K) / ((k₂ - K) ^ 2 + 2) := div_nonneg (by linarith) (by positivity)
    unfold level; linarith
  have h2 : phi (k₂ - K) ≤ 1 / 10 ^ 8 * phi K := by
    rw [Gauss.phi_eq, Gauss.phi_eq, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc exp (-(k₂ - K) ^ 2 / 2) ≤ exp (-((19 : ℕ) : ℝ) + -K ^ 2 / 2) := exp_le_exp.2 (by push_cast; nlinarith)
      _ ≤ _ := by
        rw [exp_add]
        exact mul_le_mul_of_nonneg_right ((exp_neg_nat_bound 19).trans (by norm_num)) (exp_pos _).le
  rw [div_le_iff₀ (tail_pos K)]
  refine h1.trans ((div_le_div_of_nonneg_right h2 (by positivity)).trans ?_)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (le_tail hK) (by norm_num)

/-- The rest at `k₁ = 3.7` and `ν = 3/4`. -/
theorem rest_le {K k₂ h s : ℝ} (t : ℕ) (hK : 1 ≤ K) (hK8 : K ≤ 8) (hk : 18.9 ≤ k₂) (hh : 0 < h)
    (ht : 2 * h * ((t + 4.5) / 0.916 + 1 / 2) ≤ s) : rest K 3.7 k₂ (3 / 4) h s ≤ 0.00010801 + 1 / 2.71828 ^ t := by
  have h1 : (0.916 : ℝ) ≤ log (1 + 2 * (3 / 4)) := by
    rw [le_log_iff_exp_le (by norm_num)]
    refine (Real.exp_bound' (x := 0.916) (by norm_num) (by norm_num) (n := 7) (by norm_num)).trans ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; norm_num
  have h2 : (t + 4.5) / 0.916 ≤ s / (2 * h) - 1 / 2 := by
    rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]; linarith
  have h3 : exp ((K * (3 / 4)) ^ 2 / 8) * (1 + 2 * (3 / 4) : ℝ) ^ (1 / 2 - s / (2 * h)) ≤ 1 / 2.71828 ^ t := by
    refine le_trans ?_ (exp_neg_nat_bound t)
    rw [rpow_def_of_pos (by norm_num), ← exp_add, exp_le_exp]
    have h4 : (0 : ℝ) ≤ (t + 4.5) / 0.916 := by positivity
    have h5 := mul_le_mul h1 h2 h4 (by linarith)
    rw [mul_div_cancel₀ _ (by norm_num)] at h5
    nlinarith
  have := tail_cut
  have := tail_ratio hK hK8 hk
  unfold rest; linarith

/-- The numbers `Ω` admit a line whose value at a share `s` is at most `a + b s`, with the rest. -/
def Good (K a b : ℝ) (Ω : Fin 11 → ℝ) : Prop :=
  ∃ h k₂ c₀ c₁, 0 < h ∧ K < k₂ ∧ (K + 1 / K) / (k₂ - K) ≤ 3 / 4 ∧ (∀ r, 49 * Ω r / (256 : ℕ) ≤ h) ∧ 0 ≤ c₀ ∧ 0 ≤ c₁ ∧
    (∀ A, k₂ * h ≤ A → fall (256 : ℕ) 49 K 3.7 h Ω A ≤ c₀ + c₁ * A ^ 2) ∧
    c₀ + c₁ * (k₂ * h) ^ 2 + rest K 3.7 k₂ (3 / 4) h (∑ r, Ω r) ≤ a ∧ c₁ ≤ b

theorem sum_map_blocks (f : ℝ → ℝ) (a b : ℝ) : ∑ r, f (blocks a b r) = 5 * f a + 6 * f b := by
  simp [blocks, Fin.sum_univ_succ]; ring

/-- The checks on one range: the two blocks take `ω v₁` and `ω v₂`, with `v₁ + v₂ = w` and `v₂` between `lo` and `hi`. -/
def Checks (K a b ω w lo hi h Q q l₀ A₀ x c k₂ : ℝ) (t : ℕ) : Prop :=
  let m := l₀ * (ω * w - h - 2 * q * l₀)
  0 < h ∧ 49 * ω * (w - lo) / 1280 ≤ h ∧ 49 * ω * hi / 1536 ≤ h ∧ (w - lo) ^ 2 / 5 + lo ^ 2 / 6 ≤ Q ∧
    (w - hi) ^ 2 / 5 + hi ^ 2 / 6 ≤ Q ∧ (K * h) ^ 2 / 8 + 49 / 256 * (ω ^ 2 * Q) ≤ q ∧ 18.9 ≤ k₂ ∧ k₂ * h ≤ A₀ ∧ 0 < l₀ ∧
    l₀ * (A₀ + 3.7 * h) ≤ level K ∧ 2 * q * (l₀ + (K + 1 / K) / ((3.7 + k₂) * h)) ≤ ω * w - h ∧ 0 ≤ m ∧ m ≤ 2 ∧ 0 ≤ x ∧
    x ≤ (ω * w - h) * l₀ - q * l₀ ^ 2 ∧ 1 ≤ c * ∑ i ∈ range 9, x ^ i / i.factorial ∧
    2 * h * ((t + 4.5) / 0.916 + 1 / 2) ≤ ω * w ∧
    c * (1 - m / 2 * (A₀ / (A₀ + 3.7 * h))) + c * (m / 2 / (A₀ * (A₀ + 3.7 * h))) * (k₂ * h) ^ 2 +
      (0.00010801 + 1 / 2.71828 ^ t) ≤ a ∧ c * (m / 2 / (A₀ * (A₀ + 3.7 * h))) ≤ b

theorem ends_le {w lo hi v Q : ℝ} (h1 : lo ≤ v) (h2 : v ≤ hi) (hlo : (w - lo) ^ 2 / 5 + lo ^ 2 / 6 ≤ Q)
    (hhi : (w - hi) ^ 2 / 5 + hi ^ 2 / 6 ≤ Q) : (w - v) ^ 2 / 5 + v ^ 2 / 6 ≤ Q := by
  rcases le_total v (6 * w / 11) with h | h
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) (show 0 ≤ 12 * w / 11 - lo - v by linarith)]
  · nlinarith [mul_nonneg (sub_nonneg.2 h2) (show 0 ≤ hi + v - 12 * w / 11 by linarith)]

theorem exp_le_of_sum {x y c : ℝ} (hx : 0 ≤ x) (hy : y ≤ -x) (hc : 1 ≤ c * ∑ i ∈ range 9, x ^ i / i.factorial) :
    exp y ≤ c := by
  have h4 : 0 ≤ ∑ i ∈ range 9, x ^ i / (i.factorial : ℝ) := sum_nonneg fun i _ => by positivity
  have hc0 : 0 ≤ c := by
    by_contra h
    exact absurd (hc.trans (mul_nonpos_of_nonpos_of_nonneg (not_le.1 h).le h4)) (by norm_num)
  refine (exp_le_exp.2 hy).trans ?_
  rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  exact hc.trans (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hx 9) hc0)

theorem good_of_checks {K a b ω w lo hi h Q q l₀ A₀ x c k₂ : ℝ} {t : ℕ} (hK : 7 ≤ K) (hK8 : K ≤ 8) (hω : 0 ≤ ω)
    (H : Checks K a b ω w lo hi h Q q l₀ A₀ x c k₂ t) {v₁ v₂ : ℝ} (h1 : 0 ≤ v₁) (h2 : 0 ≤ v₂) (hw : v₁ + v₂ = w)
    (hlo : lo ≤ v₂) (hhi : v₂ ≤ hi) : Good K a b (blocks (ω * v₁ / 5) (ω * v₂ / 6)) := by
  obtain ⟨hh, hh1, hh2, hQ1, hQ2, hq, hk, hA, hl, hl0, hp, hm0, hm2, hx0, hx, hc, ht, ha, hb⟩ := H
  have hs : ∑ r, blocks (ω * v₁ / 5) (ω * v₂ / 6) r = ω * w := by
    rw [sum_map_blocks (fun y => y), ← hw]; ring
  have hQ : v₁ ^ 2 / 5 + v₂ ^ 2 / 6 ≤ Q := by
    obtain rfl : v₁ = w - v₂ := by linarith
    exact ends_le hlo hhi hQ1 hQ2
  have hA0 : 0 < A₀ := lt_of_lt_of_le (mul_pos (by linarith) hh) hA
  have hce : exp (-((ω * w - h) * l₀) + q * l₀ ^ 2) ≤ c := exp_le_of_sum hx0 (by linarith only [hx]) hc
  have hc0 : 0 ≤ c := (exp_pos _).le.trans hce
  refine ⟨h, k₂, _, _, hh, by linarith, ?_, fun r => ?_, mul_nonneg hc0 ?_, by positivity, fun A hA' =>
    fall_le_line (by norm_num) (by norm_num) (fun r => ?_) (by linarith) (by norm_num) (by linarith) hh
      (by rw [hs]) ?_ hA hl hl0 hp rfl hm2 hce hA', ?_, hb⟩
  · have : 1 / K ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) hK
    rw [div_le_iff₀ (by linarith)]; linarith
  · have h3 := mul_le_mul_of_nonneg_left (show v₁ ≤ w - lo by linarith) hω
    have h4 := mul_le_mul_of_nonneg_left hhi hω
    unfold blocks; push_cast; split_ifs <;> linarith
  · exact sub_nonneg.2 (mul_le_one₀ (by linarith only [hm2]) (by positivity)
      ((div_le_one (by positivity)).2 (by linarith only [hh])))
  · unfold blocks; split_ifs <;> positivity
  · rw [sum_map_blocks (fun y => y ^ 2)]
    have := mul_le_mul_of_nonneg_left hQ (sq_nonneg ω)
    push_cast; linarith only [this, hq]
  · have := rest_le t (by linarith) hK8 hk hh ht
    rw [hs]; linarith

theorem means {x y θ t : ℝ} (hx : 0 < x) (hy : 0 < y) (h : 0 ≤ 11 * log x + 17 * log y) (hθ : 0 < θ) (ht : 0 < t)
    (hp : t ^ 28 ≤ θ ^ 17) : t ≤ 11 / 28 * x + 17 / 28 * (θ * y) := by
  have h1 := Gauss.log_le_of_pow ht hp
  have h2 := log_le_sub_one_of_pos (div_pos hx ht)
  have h3 := log_le_sub_one_of_pos (div_pos (mul_pos hθ hy) ht)
  rw [log_div hx.ne' ht.ne'] at h2
  rw [log_div (by positivity) ht.ne', log_mul hθ.ne' hy.ne'] at h3
  have h4 : 1 ≤ (11 / 28 * x + 17 / 28 * (θ * y)) / t := by
    rw [add_div, mul_div_assoc, mul_div_assoc]; push_cast at h1; linarith
  rwa [one_le_div ht] at h4

/-- Each hard pair leaves room for numbers in one of four ranges. -/
theorem ranges {ρ₁ ρ₂ : ℝ} (h1 : 0 < ρ₁) (h2 : 0 < ρ₂) (h : Hard ρ₂ ρ₁) :
    ∃ v₁ v₂, 0 ≤ v₁ ∧ 0 ≤ v₂ ∧ v₁ ≤ 11 / 28 * (ρ₁ / 6.3) ∧ v₂ ≤ 17 / 28 * (ρ₂ / 1.41) ∧
      ((v₁ + v₂ = 1.05587 ∧ 0 ≤ v₂ ∧ v₂ ≤ 0.4675) ∨ (v₁ + v₂ = 1 ∧ 0.4675 ≤ v₂ ∧ v₂ ≤ 0.65572) ∨
        (v₁ + v₂ = 1.00451 ∧ 0.65571 ≤ v₂ ∧ v₂ ≤ 0.74072) ∨ (v₁ + v₂ = 1.02962 ∧ 0.74071 ≤ v₂ ∧ v₂ ≤ 1.02962)) := by
  have hx : 0 < ρ₁ / 6.3 := by positivity
  have hy : 0 < ρ₂ / 1.41 := by positivity
  have line : 0 ≤ 11 * log (ρ₁ / 6.3) + 17 * log (ρ₂ / 1.41) := by
    rw [log_div h1.ne' (by norm_num), log_div h2.ne' (by norm_num)]; linarith [Gauss.hard_line h]
  generalize ρ₁ / 6.3 = x at *
  generalize ρ₂ / 1.41 = y at *
  rcases le_total y 0.77 with a | a
  · have := means hx hy line (θ := 1.9451) (t := 1.497714) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨1.05587 - 17 / 28 * y, 17 / 28 * y, by linarith, by linarith, by linarith, le_rfl,
      .inl ⟨by ring, by linarith, by linarith⟩⟩
  rcases le_total y 1.08 with b | b
  · have := means hx hy line (θ := 1) (t := 1) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨1 - 17 / 28 * y, 17 / 28 * y, by linarith, by linarith, by linarith, le_rfl,
      .inr (.inl ⟨by ring, by linarith, by linarith⟩)⟩
  rcases le_total y 1.22 with c | c
  · have := means hx hy line (θ := 0.8221) (t := 0.887865) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨1.00451 - 17 / 28 * y, 17 / 28 * y, by linarith, by linarith, by linarith, le_rfl,
      .inr (.inr (.inl ⟨by ring, by linarith, by linarith⟩))⟩
  rcases le_total (17 / 28 * y) 1.02962 with d | d
  · have := means hx hy line (θ := 0.6028) (t := 0.735417) (by norm_num) (by norm_num) (by norm_num)
    exact ⟨1.02962 - 17 / 28 * y, 17 / 28 * y, by linarith, by linarith, by linarith, le_rfl,
      .inr (.inr (.inr ⟨by ring, by linarith, d⟩))⟩
  · exact ⟨0, 1.02962, le_rfl, by norm_num, by positivity, d, .inr (.inr (.inr ⟨by ring, by norm_num, le_rfl⟩))⟩

/-- One line serves in all four ranges. -/
def AllGood (K a b ω : ℝ) : Prop :=
  ∀ v₁ v₂, 0 ≤ v₁ → 0 ≤ v₂ → ((v₁ + v₂ = 1.05587 ∧ 0 ≤ v₂ ∧ v₂ ≤ 0.4675) ∨ (v₁ + v₂ = 1 ∧ 0.4675 ≤ v₂ ∧ v₂ ≤ 0.65572) ∨
    (v₁ + v₂ = 1.00451 ∧ 0.65571 ≤ v₂ ∧ v₂ ≤ 0.74072) ∨ (v₁ + v₂ = 1.02962 ∧ 0.74071 ≤ v₂ ∧ v₂ ≤ 1.02962)) →
    Good K a b (blocks (ω * v₁ / 5) (ω * v₂ / 6))

end LowerBounds.Reject.AnyLaw.Covariance
