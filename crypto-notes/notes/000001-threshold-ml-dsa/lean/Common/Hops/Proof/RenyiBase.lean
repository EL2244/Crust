import Common.Hops.Statement.Layers
/-! # Hölder's and Jensen's inequalities for sums, and the chain rule for moments -/
noncomputable section
namespace Common.Hop.Moment
open Classical Function
open scoped ENNReal
variable {β γ : Type}

/-- Hölder's inequality with the weights θ and 1 - θ. -/
theorem holder (x y : β → ℝ≥0∞) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    ∑' b, x b ^ θ * y b ^ (1 - θ) ≤ (∑' b, x b) ^ θ * (∑' b, y b) ^ (1 - θ) := by
  have h2 : 0 < 1 - θ := by linarith
  have c : (θ⁻¹).HolderConjugate (1 - θ)⁻¹ := Real.HolderConjugate.inv_one_sub_inv h0 h1
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => (ENNReal.inner_le_Lp_mul_Lq s (fun b => x b ^ θ) (fun b => y b ^ (1 - θ)) c).trans ?_
  simp only [ENNReal.rpow_rpow_inv h0.ne', ENNReal.rpow_rpow_inv h2.ne', one_div, inv_inv]
  gcongr <;> exact ENNReal.sum_le_tsum s
theorem split_rpow {x : ℝ≥0∞} (hx : x ≠ ⊤) {θ : ℝ} (h0 : 0 < θ) : x ^ θ * x ^ (1 - θ) = x := by
  by_cases z : x = 0
  · simp [z, h0]
  · rw [← ENNReal.rpow_add _ _ z hx]; simp
theorem jensen (P : PMF β) (y : β → ℝ≥0∞) {θ : ℝ} (h0 : 0 < θ) (h1 : θ ≤ 1) : avg P (fun b => y b ^ θ) ≤ avg P y ^ θ := by
  rcases h1.eq_or_lt with rfl | h1
  · simp
  have := holder (fun b => P b * y b) P h0 h1
  rw [P.tsum_coe, ENNReal.one_rpow, mul_one] at this
  refine le_trans (le_of_eq (tsum_congr fun b => ?_)) this
  rw [ENNReal.mul_rpow_of_nonneg _ _ h0.le, mul_right_comm, split_rpow (P.apply_ne_top b) h0]
/-- Hölder's inequality for means. -/
theorem holder_avg (P : PMF β) (x y : β → ℝ≥0∞) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    avg P (fun b => x b ^ θ * y b ^ (1 - θ)) ≤ avg P x ^ θ * avg P y ^ (1 - θ) := by
  refine le_trans (le_of_eq (tsum_congr fun b => ?_)) (holder (fun b => P b * x b) (fun b => P b * y b) h0 h1)
  rw [ENNReal.mul_rpow_of_nonneg _ _ h0.le, ENNReal.mul_rpow_of_nonneg _ _ (by linarith), mul_mul_mul_comm,
    split_rpow (P.apply_ne_top b) h0]
/-- A term of a moment, raised to 1/a, gives back x against y. -/
theorem root_term {a : ℝ} (ha : 1 < a) (x : ℝ≥0∞) {y : ℝ≥0∞} (hy : y ≠ ⊤) :
    x ≤ (x ^ a * y ^ (1 - a)) ^ a⁻¹ * y ^ (1 - a⁻¹) ∨ (y = 0 ∧ x ^ a * y ^ (1 - a) = ⊤) := by
  have a0 : 0 < a := by linarith
  by_cases z : y = 0
  · by_cases zx : x = 0
    · exact .inl (by simp [zx])
    · refine .inr ⟨z, ?_⟩
      rw [z, ENNReal.zero_rpow_of_neg (by linarith), ENNReal.mul_top (by simp [zx, a0, a0.le])]
  · refine .inl (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.rpow_rpow_inv a0.ne', ← ENNReal.rpow_mul, mul_assoc,
      ← ENNReal.rpow_add _ _ z hy, show (1 - a) * a⁻¹ + (1 - a⁻¹) = 0 by field_simp; ring, ENNReal.rpow_zero, mul_one]
/-- The map (x, y) to x^a y^(1 - a) is subadditive. -/
theorem subadd {a : ℝ} (ha : 1 < a) (x y : β → ℝ≥0∞) (hy : ∑' b, y b ≠ ⊤) :
    (∑' b, x b) ^ a * (∑' b, y b) ^ (1 - a) ≤ ∑' b, x b ^ a * y b ^ (1 - a) := by
  have a0 : 0 < a := by linarith
  by_cases t : ∑' b, x b ^ a * y b ^ (1 - a) = ⊤
  · simp [t]
  have hb (b) : x b ≤ (x b ^ a * y b ^ (1 - a)) ^ a⁻¹ * y b ^ (1 - a⁻¹) :=
    (root_term ha (x b) (ne_top_of_le_ne_top hy (ENNReal.le_tsum b))).resolve_right fun h =>
      t (top_le_iff.1 (h.2 ▸ ENNReal.le_tsum (f := fun b => x b ^ a * y b ^ (1 - a)) b))
  have h := (ENNReal.tsum_le_tsum hb).trans (holder _ y (inv_pos.2 a0) (inv_lt_one_of_one_lt₀ ha))
  by_cases z : ∑' b, y b = 0
  · rw [z, ENNReal.zero_rpow_of_pos (by simpa using inv_lt_one_of_one_lt₀ ha), mul_zero, nonpos_iff_eq_zero] at h
    simp [h, a0]
  calc _ ≤ ((∑' b, x b ^ a * y b ^ (1 - a)) ^ a⁻¹ * (∑' b, y b) ^ (1 - a⁻¹)) ^ a * (∑' b, y b) ^ (1 - a) := by gcongr
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ a0.le, ENNReal.rpow_inv_rpow a0.ne', ← ENNReal.rpow_mul, mul_assoc,
        ← ENNReal.rpow_add _ _ z hy, show (1 - a⁻¹) * a + (1 - a) = 0 by field_simp; ring, ENNReal.rpow_zero, mul_one]
theorem moment_bind {a : ℝ} (ha : 1 < a) (P P' : PMF β) (K K' : β → PMF γ) (w : γ → ℝ≥0∞) :
    moment a (P.bind K) (P'.bind K') w ≤ moment a P P' fun b => moment a (K b) (K' b) w := by
  unfold moment
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun c => ?_
  have := subadd ha (fun b => P b * K b c) (fun b => P' b * K' b c) ((P'.bind K').apply_ne_top c)
  rw [PMF.bind_apply, PMF.bind_apply]
  refine (mul_le_mul_left this _).trans (le_of_eq ?_)
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun b => ?_
  rw [ENNReal.mul_rpow_of_ne_top (P.apply_ne_top b) ((K b).apply_ne_top c),
    ENNReal.mul_rpow_of_ne_top (P'.apply_ne_top b) ((K' b).apply_ne_top c)]
  ring
theorem moment_self {a : ℝ} (ha : 1 < a) (P : PMF β) (w : β → ℝ≥0∞) : moment a P P w = avg P w :=
  tsum_congr fun b => by rw [split_rpow (P.apply_ne_top b) (by linarith)]
theorem moment_map {a : ℝ} (ha : 1 < a) (P P' : PMF β) (f : β → γ) (w : γ → ℝ≥0∞) :
    moment a (P.map f) (P'.map f) w ≤ moment a P P' fun b => w (f b) := by
  refine (moment_bind ha P P' (fun b => .pure (f b)) (fun b => .pure (f b)) w).trans (le_of_eq ?_)
  simp only [moment_self ha, avg_pure]
theorem moment_const (a : ℝ) (P P' : PMF β) (c : ℝ≥0∞) : moment a P P' (fun _ => c) = moment a P P' 1 * c := by
  simp only [moment, Pi.one_apply, mul_one, ENNReal.tsum_mul_right]
theorem moment_mono (a : ℝ) (P P' : PMF β) {w w' : β → ℝ≥0∞} (h : ∀ b, w b ≤ w' b) : moment a P P' w ≤ moment a P P' w' :=
  ENNReal.tsum_le_tsum fun b => mul_le_mul_right (h b) _
theorem moment_each {a : ℝ} (ha : 1 < a) : ∀ (n : ℕ) (P P' : Fin n → PMF β),
    moment a (each n P) (each n P') 1 ≤ ∏ i, moment a (P i) (P' i) 1
  | 0, _, _ => by
    show moment a (PMF.pure _) (PMF.pure _) 1 ≤ _
    simp [moment_self ha, avg_pure]
  | n + 1, P, P' => by
    have e (P : Fin (n + 1) → PMF β) : each (n + 1) P =
        (P 0).bind fun b => (each n fun i => P i.succ).map (Fin.cons (α := fun _ => β) b) := rfl
    rw [e, e, Fin.prod_univ_succ]
    rw [← moment_const]
    exact (moment_bind ha ..).trans (moment_mono _ _ _ fun b =>
      (moment_map ha _ _ (Fin.cons (α := fun _ => β) b) 1).trans (moment_each ha n (fun i => P i.succ) fun i => P' i.succ))
end Common.Hop.Moment
