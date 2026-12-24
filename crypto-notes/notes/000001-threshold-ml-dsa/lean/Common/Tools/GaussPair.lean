import Common.Tools.GaussReject
/-! # Tails and rejection sampling for a Gaussian pair with two widths -/
noncomputable section
open Real Finset
open scoped ENNReal
namespace Common.Gauss
variable {m : ℕ}

/-- The tail of a linear form around any real centres, above the smoothing width. -/
theorem linear_tail_centre {α : ℝ} {s : Fin m → ℝ} (hα : 1 ≤ α) (hs : ∀ i, α ≤ s i) (u v : Fin m → ℝ) {V T : ℝ}
    (hV : 0 < V) (hv : ∑ i, v i ^ 2 * s i ^ 2 ≤ V) (hT : 0 ≤ T) :
    mean (each m fun i => gauss (s i) (u i)) (fun x => ind (T ≤ ∑ i, v i * (x i - u i))) ≤
      .ofReal (((1 + delta α) / (1 - delta α)) ^ m * exp (-T ^ 2 / (2 * V))) := by
  have hK : 0 < (1 + delta α) / (1 - delta α) :=
    div_pos (by linarith [delta_nonneg α]) (by linarith [delta_lt_one hα])
  set K := (1 + delta α) / (1 - delta α)
  have e : ∀ x : Fin m → ℤ, ENNReal.ofReal (exp (T / V * ∑ i, v i * (x i - u i))) =
      ∏ i, .ofReal (exp (T / V * v i * (x i - u i))) := fun x => by
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (exp_pos _).le, ← exp_sum, mul_sum]
    simp only [mul_assoc]
  refine (chernoff _ (fun x : Fin m → ℤ => ∑ i, v i * (x i - u i)) (l := T / V)
    (K := log (K ^ m) + (T / V) ^ 2 * V / 2) (by positivity) ?_).trans_eq ?_
  · simp only [e]
    rw [mean_each_prod (fun i => gauss (s i) (u i)) fun i x => .ofReal (exp (T / V * v i * (x - u i)))]
    refine (prod_le_prod' fun i _ => mgf_le_centre hα (hs i) (u i) _).trans ?_
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => by positivity, prod_mul_distrib, prod_const, card_univ,
      Fintype.card_fin, ← exp_sum, exp_add, exp_log (by positivity)]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (by positivity))
    calc _ = (T / V) ^ 2 * (∑ i, v i ^ 2 * s i ^ 2) / 2 := by
          rw [mul_sum, sum_div]; exact sum_congr rfl fun i _ => by ring
      _ ≤ _ := by gcongr
  · rw [add_sub_assoc, exp_add, exp_log (by positivity)]
    congr 3; field_simp; ring

variable {s1 s2 : ℝ}

/-- The tail of a linear form in both parts. -/
theorem linear_tail₂ (h1 : s1 ≠ 0) (h2 : s2 ≠ 0) (a : Vec 5 ℝ × Vec 6 ℝ) {V T : ℝ} (hV : 0 < V)
    (hv : ∑ i, a.1 i ^ 2 * s1 ^ 2 + ∑ i, a.2 i ^ 2 * s2 ^ 2 ≤ V) (hT : 0 ≤ T) :
    mean (gauss₂ s1 s2) (fun x => ind (T ≤ ∑ i, a.1 i * x.1 i + ∑ i, a.2 i * x.2 i)) ≤
      .ofReal (exp (-T ^ 2 / (2 * V))) := by
  refine (chernoff _ (fun x : Pair => ∑ i, a.1 i * x.1 i + ∑ i, a.2 i * x.2 i) (l := T / V)
    (K := (T / V) ^ 2 * V / 2) (by positivity) ?_).trans_eq (by congr 2; field_simp; ring)
  simp only [mean_gauss₂, mul_add, exp_add, ENNReal.ofReal_mul (exp_pos _).le, mean_mul, mean_mul_const]
  refine (mul_le_mul' (mgf_linear (s := fun _ => s1) (fun _ => h1) a.1 _)
    (mgf_linear (s := fun _ => s2) (fun _ => h2) a.2 _)).trans ?_
  rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← add_div, ← mul_add]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.2 (by gcongr))

/-- The infinity norms of both parts. -/
theorem size_tail₂ (h1 : s1 ≠ 0) (h2 : s2 ≠ 0) (b1 b2 : ℕ) :
    mean (gauss₂ s1 s2) (fun x => ind (b1 < size x.1 ∨ b2 < size x.2)) ≤
      .ofReal (2560 * exp (-((b1 : ℝ) + 1) ^ 2 / (2 * s1 ^ 2))) + .ofReal (3072 * exp (-((b2 : ℝ) + 1) ^ 2 / (2 * s2 ^ 2))) := by
  refine (mean_ind_or_le _ _ _).trans (add_le_add ?_ ?_) <;> simp only [mean_gauss₂, mean_const]
  · exact (size_tail h1 b1).trans_eq (by norm_num)
  · exact (size_tail h2 b2).trans_eq (by norm_num)

/-- The exponent `∑ (-2 z v + v²)/(2 s²)` over both parts. -/
def shiftExponent (s1 s2 : ℝ) (v z : Pair) : ℝ :=
  ∑ i, (-2 * z.1 i * v.1 i + (v.1 i : ℝ) ^ 2) / (2 * s1 ^ 2) + ∑ i, (-2 * z.2 i * v.2 i + (v.2 i : ℝ) ^ 2) / (2 * s2 ^ 2)

theorem gauss₂_ratio (h1 : s1 ≠ 0) (h2 : s2 ≠ 0) (v z : Pair) :
    gauss₂ s1 s2 z = .ofReal (exp (shiftExponent s1 s2 v z)) * (gauss₂ s1 s2).map (· + v) z := by
  have part : ∀ {n} {s : ℝ}, s ≠ 0 → ∀ v z : Fin n → ℤ, ∏ i, gauss s 0 (z i) =
      .ofReal (exp (∑ i, (-2 * z i * v i + (v i : ℝ) ^ 2) / (2 * s ^ 2))) * ∏ i, gauss s (v i) (z i) := fun hs v z => by
    simpa only [each_apply] using each_gauss_ratio (s := fun _ => _) (fun _ => hs) v z
  rw [gauss₂_map_add h1 h2, gauss₂_apply, indep₂_apply, part h1 v.1, part h2 v.2, shiftExponent, exp_add,
    ENNReal.ofReal_mul (exp_pos _).le, mul_mul_mul_comm]

theorem gauss₂_shift_pos (h1 : s1 ≠ 0) (h2 : s2 ≠ 0) (v z : Pair) : 0 < (gauss₂ s1 s2).map (· + v) z := by
  rw [gauss₂_map_add h1 h2, indep₂_apply]
  exact ENNReal.mul_pos (prod_ne_zero_iff.2 fun i _ => (gauss_pos h1 _ _).ne')
    (prod_ne_zero_iff.2 fun i _ => (gauss_pos h2 _ _).ne')

/-- **Gaussian rejection sampling on pairs.** For `‖v₁‖²/s1² + ‖v₂‖²/s2² ≤ D²` and `M = exp(r D + D²/2)`, the response
`y + v`, kept with probability `min(1, exp(shiftExponent)/M)`, is within `exp(-r²/2)/M` of a centred pair kept with
probability `1/M`. -/
theorem rejection_gauss₂ {D r : ℝ} (h1 : s1 ≠ 0) (h2 : s2 ≠ 0) (hD : 0 < D) (hr : 0 ≤ r) (v : Pair)
    (hv : ∑ i, (v.1 i : ℝ) ^ 2 / s1 ^ 2 + ∑ i, (v.2 i : ℝ) ^ 2 / s2 ^ 2 ≤ D ^ 2) :
    let M := exp (r * D + D ^ 2 / 2)
    statDist (keepWith ((gauss₂ s1 s2).map (· + v)) fun z => .ofReal (exp (shiftExponent s1 s2 v z)) / .ofReal M)
      (keepWith (gauss₂ s1 s2) fun _ => (ENNReal.ofReal M)⁻¹) ≤ exp (-r ^ 2 / 2) / M := by
  intro M
  have sq : ∀ {n} (x : Fin n → ℤ) {s : ℝ}, s ≠ 0 → ∑ i, (-(x i : ℝ) / s ^ 2) ^ 2 * s ^ 2 = ∑ i, (x i : ℝ) ^ 2 / s ^ 2 :=
    fun x s hs => sum_congr rfl fun i _ => by field_simp
  have lin : ∀ {n} (x z : Fin n → ℤ) {s : ℝ}, s ≠ 0 → ∑ i, (-2 * z i * x i + (x i : ℝ) ^ 2) / (2 * s ^ 2) =
      ∑ i, -(x i : ℝ) / s ^ 2 * z i + (∑ i, (x i : ℝ) ^ 2 / s ^ 2) / 2 := fun x z s hs => by
    rw [sum_div, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by field_simp
  have tail := linear_tail₂ h1 h2 (fun i => -(v.1 i : ℝ) / s1 ^ 2, fun i => -(v.2 i : ℝ) / s2 ^ 2) (V := D ^ 2) (T := r * D)
    (by positivity) (by rwa [sq _ h1, sq _ h2]) (by positivity)
  have bad : mean (gauss₂ s1 s2) (fun z => ind (ENNReal.ofReal M * (gauss₂ s1 s2).map (· + v) z < gauss₂ s1 s2 z)) ≤
      .ofReal (exp (-r ^ 2 / 2)) := by
    refine (mean_ind_mono _ fun z _ hz => ?_).trans (tail.trans_eq (by congr 2; field_simp))
    rw [gauss₂_ratio h1 h2 v z] at hz
    have h := exp_lt_exp.1 ((ENNReal.ofReal_lt_ofReal_iff (exp_pos _)).1 (lt_of_mul_lt_mul_right' hz))
    rw [shiftExponent, lin _ _ h1, lin _ _ h2] at h
    dsimp only
    linarith
  have h := (rejection _ _ (ENNReal.one_le_ofReal.2 (one_le_exp (by positivity))) bad).2
  have acc : ∀ z, gauss₂ s1 s2 z / (.ofReal M * (gauss₂ s1 s2).map (· + v) z) =
      .ofReal (exp (shiftExponent s1 s2 v z)) / .ofReal M := fun z => by
    conv_lhs => rw [gauss₂_ratio h1 h2 v z]
    exact ENNReal.mul_div_mul_right _ _ (gauss₂_shift_pos h1 h2 v z).ne' (PMF.apply_ne_top _ _)
  rw [funext acc] at h
  rw [statDist_le_iff (by positivity), ENNReal.ofReal_div_of_pos (exp_pos _)]
  exact h

/-- Noise flooding on pairs. -/
theorem statDist_shift₂ {T1 T2 : ℝ} (h1 : s1 ≠ 0) (h2 : s2 ≠ 0) (t : Pair) (t1 : ∑ i, (t.1 i : ℝ) ^ 2 ≤ T1)
    (t2 : ∑ i, (t.2 i : ℝ) ^ 2 ≤ T2) :
    statDist ((gauss₂ s1 s2).map (· + t)) (gauss₂ s1 s2) ≤ √(exp (T1 / s1 ^ 2 + T2 / s2 ^ 2) - 1) / 2 := by
  have a1 : 0 ≤ T1 := (sum_nonneg fun i _ => sq_nonneg _).trans t1
  have a2 : 0 ≤ T2 := (sum_nonneg fun i _ => sq_nonneg _).trans t2
  refine statDist_le_sqrt _ _ (fun x => ?_) (one_le_exp (by positivity))
    ((renyi_shift₂ h1 h2 one_lt_two t t1 t2).1.trans_eq ?_)
  · simpa [show (fun x : Pair => x) = id from rfl, PMF.map_id] using (gauss₂_shift_pos h1 h2 0 x).ne'
  · congr 2; field_simp; ring

end Common.Gauss
