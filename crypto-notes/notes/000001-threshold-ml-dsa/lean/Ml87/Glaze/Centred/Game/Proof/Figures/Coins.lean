import Ml87.Glaze.Centred.Game.Proof.Figures.Order
-- A copy of `Glaze.Centred.Game.Proof.Figures.Coins` at the constants of ML-DSA-87.
/-! # The coins of the last rounding lie below a normal value in convex order -/
noncomputable section
namespace Glaze.Game.Qty
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical Function
open Finset hiding image
open scoped ENNReal NNReal

/-- The error of a rounding at random of m / N, for the coin k. -/
def slip (N : ℕ) (m : ℤ) (k : Fin N) : ℝ := ((m + k.val) / N : ℤ) - m / N
theorem hermite {N : ℕ} (hN : 0 < N) (m : ℤ) : ∑ k ∈ range N, (m + k) / (N : ℤ) = m := by
  have step (m : ℤ) : ∑ k ∈ range N, (m + 1 + k) / (N : ℤ) = ∑ k ∈ range N, (m + k) / (N : ℤ) + 1 := by
    have a := sum_range_succ (fun k : ℕ => (m + k) / (N : ℤ)) N
    have b := sum_range_succ' (fun k : ℕ => (m + k) / (N : ℤ)) N
    have c : (m + N) / (N : ℤ) = m / N + 1 := Int.add_ediv_of_dvd_right (dvd_refl _) |>.trans
      (by rw [Int.ediv_self (Nat.cast_ne_zero.2 hN.ne')])
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero] at b
    simp only [add_assoc, add_comm (1 : ℤ)]
    linarith
  induction m using Int.induction_on with
  | zero =>
    refine sum_eq_zero fun k hk => ?_
    rw [zero_add]
    exact Int.ediv_eq_zero_of_lt (Nat.cast_nonneg _) (Nat.cast_lt.2 (mem_range.1 hk))
  | succ n ih => rw [step, ih]
  | pred n ih =>
    have := step (-(n : ℤ) - 1)
    rw [sub_add_cancel, ih] at this
    linarith
theorem sum_slip {N : ℕ} (hN : 0 < N) (m : ℤ) : ∑ k, slip N m k = 0 := by
  have h : ((∑ k : Fin N, (m + k.val) / (N : ℤ) : ℤ) : ℝ) = m := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (m + k) / (N : ℤ)), hermite hN]
  have N0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  simp only [slip, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Int.cast_sum, h]
  field_simp
  ring
theorem abs_slip {N : ℕ} (m : ℤ) (k : Fin N) : |slip N m k| ≤ 1 := by
  have hN : (0 : ℤ) < N := Nat.cast_pos.2 k.pos
  have N0 : (0 : ℝ) < N := Nat.cast_pos.2 k.pos
  have a := Int.mul_ediv_add_emod (m + k.val) N
  have b := Int.emod_nonneg (m + k.val) hN.ne'
  have c := Int.emod_lt_of_pos (m + k.val) hN
  have k1 : (k.val : ℤ) < N := Nat.cast_lt.2 k.2
  have k0 : (0 : ℤ) ≤ k.val := Nat.cast_nonneg _
  have l : (m : ℝ) ≤ (((m + k.val) / N : ℤ) + 1) * N := by exact_mod_cast (by linarith : m ≤ ((m + k.val) / N + 1) * N)
  have u : (((m + k.val) / N : ℤ) - 1 : ℝ) * N ≤ m := by exact_mod_cast (by linarith : ((m + k.val) / N - 1) * N ≤ m)
  rw [← div_le_iff₀ N0] at l
  rw [← le_div_iff₀ N0] at u
  exact abs_le.2 ⟨by rw [slip]; linarith, by rw [slip]; linarith⟩

theorem Cx.even {φ : ℝ → ℝ} (h : Cx φ) : Cx fun x => (φ x + φ (-x)) / 2 := by
  have n : ConvexOn ℝ Set.univ fun x => φ (-x) := by simpa [Function.comp_def] using h.1.comp_linearMap (-LinearMap.id)
  refine ⟨?_, fun x => div_nonneg (add_nonneg (h.2 _) (h.2 _)) zero_le_two⟩
  simpa [div_eq_inv_mul] using (h.1.add n).smul (c := 2⁻¹) (by norm_num)
/-- A coin lies below a fair sign. -/
theorem slip_sign {N : ℕ} [Nonempty (Fin N)] (m : ℤ) (c : ℝ) {φ : ℝ → ℝ} (h : Cx φ) :
    mean (Common.unif (Fin N)) (fun k => .ofReal (φ (c * slip N m k))) ≤ .ofReal ((φ c + φ (-c)) / 2) := by
  have hN : 0 < N := Fin.pos_iff_nonempty.2 inferInstance
  have chord (k : Fin N) : φ (c * slip N m k) ≤ (φ c + φ (-c)) / 2 + (φ c - φ (-c)) / 2 * slip N m k := by
    obtain ⟨l, u⟩ := abs_le.1 (abs_slip m k)
    have := h.1.2 (Set.mem_univ c) (Set.mem_univ (-c)) (by linarith : 0 ≤ (1 + slip N m k) / 2)
      (by linarith : 0 ≤ (1 - slip N m k) / 2) (by ring)
    simp only [smul_eq_mul] at this
    rw [show (1 + slip N m k) / 2 * c + (1 - slip N m k) / 2 * -c = c * slip N m k by ring] at this
    linarith
  rw [mean_unif, ← ENNReal.ofReal_sum_of_nonneg fun k _ => h.2 _, Fintype.card_fin, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 hN)]
  refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ (Nat.cast_pos.2 hN)).2 ((sum_le_sum fun k _ => chord k).trans_eq ?_))
  rw [sum_add_distrib, ← mul_sum, sum_slip hN, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem gaussian_neg (v : ℝ≥0) : (gaussianReal 0 v).map (fun x => -x) = gaussianReal 0 v := by
  rw [gaussianReal_map_neg, neg_zero]
/-- The mean size of a normal value. -/
theorem integral_abs_gaussian (c : ℝ) : ∫ x, |x| ∂gaussianReal 0 (π / 2 * c ^ 2).toNNReal = |c| := by
  rcases eq_or_ne c 0 with rfl | c0
  · simp
  have pi := pi_pos
  have c2 : 0 < c ^ 2 := by positivity
  have v0 : 0 < π / 2 * c ^ 2 := by positivity
  rw [integral_gaussianReal_eq_integral_smul (by simpa using v0)]
  have e (x : ℝ) : gaussianPDFReal 0 (π / 2 * c ^ 2).toNNReal x • |x| =
      (fun y => (π * |c|)⁻¹ * (y ^ (1 : ℝ) * exp (-(π * c ^ 2)⁻¹ * y ^ (2 : ℝ)))) |x| := by
    simp only [gaussianPDFReal, Real.coe_toNNReal _ v0.le, smul_eq_mul, rpow_one, rpow_two, sq_abs, sub_zero]
    rw [show 2 * π * (π / 2 * c ^ 2) = (π * |c|) ^ 2 by rw [mul_pow, sq_abs]; ring, sqrt_sq (by positivity),
      show -x ^ 2 / (2 * (π / 2 * c ^ 2)) = -(π * c ^ 2)⁻¹ * x ^ 2 by field_simp]
    ring
  simp only [e]
  rw [integral_comp_abs (f := fun y => (π * |c|)⁻¹ * (y ^ (1 : ℝ) * exp (-(π * c ^ 2)⁻¹ * y ^ (2 : ℝ)))), integral_const_mul,
    integral_rpow_mul_exp_neg_mul_rpow two_pos (by norm_num) (by positivity)]
  norm_num [rpow_neg_one]
  have : |c| ≠ 0 := abs_ne_zero.2 c0
  rw [← sq_abs c]
  field_simp
/-- A fair sign lies below a normal value of variance π / 2. -/
theorem sign_gaussian (c : ℝ) {φ : ℝ → ℝ} (h : Cx φ) :
    .ofReal ((φ c + φ (-c)) / 2) ≤ ∫⁻ x, .ofReal (φ x) ∂gaussianReal 0 (π / 2 * c ^ 2).toNNReal := by
  have i : Integrable (fun x : ℝ => |x|) (gaussianReal 0 (π / 2 * c ^ 2).toNNReal) :=
    (memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1)).abs
  have j := h.even.jensen i
  rw [integral_abs_gaussian] at j
  have e : (φ c + φ (-c)) / 2 = (φ |c| + φ (-|c|)) / 2 := by
    rcases abs_choice c with a | a <;> rw [a]
    rw [neg_neg, add_comm]
  refine e ▸ j.trans (sym_le (gaussian_neg _) ((h.even.meas.comp measurable_abs).ennreal_ofReal) h.meas.ennreal_ofReal fun r hr => ?_)
  have p := h.even.2 r
  rw [abs_neg, abs_of_nonneg hr, ← ENNReal.ofReal_add p p, ← ENNReal.ofReal_add (h.2 _) (h.2 _), add_halves]
/-- A larger variance gives larger integrals of convex tests. -/
theorem gaussian_mono {v w : ℝ≥0} (hvw : v ≤ w) {φ : ℝ → ℝ} (h : Cx φ) :
    ∫⁻ x, .ofReal (φ x) ∂gaussianReal 0 v ≤ ∫⁻ x, .ofReal (φ x) ∂gaussianReal 0 w := by
  have e : gaussianReal 0 w = (gaussianReal 0 v).conv (gaussianReal 0 (w - v)) := by
    rw [gaussianReal_conv_gaussianReal, add_zero, add_tsub_cancel_of_le hvw]
  rw [e, Measure.lintegral_conv h.meas.ennreal_ofReal]
  refine lintegral_mono fun x => ?_
  have := (h.shift φ x).jensen (μ := gaussianReal 0 (w - v)) (f := fun y => y) (memLp_one_iff_integrable.1 (memLp_id_gaussianReal 1))
  simpa using this

theorem gaussian_sum {ι α : Type} [Fintype ι] [DecidableEq ι] {P : PMF (ι → α)} {p : ι → PMF α} (re : Redraws P p) (Y : ι → α → ℝ)
    (v : ι → ℝ≥0) (h : ∀ i, Below Cx (p i) (Y i) (gaussianReal 0 (v i))) :
    Below Cx P (fun x => ∑ i, Y i (x i)) (gaussianReal 0 (∑ i, v i)) :=
  below_sum Cx.shift Cx.meas re Y (fun i => gaussianReal 0 (v i)) (fun s => gaussianReal 0 (∑ i ∈ s, v i)) (by simp)
    (fun i s hi => by rw [gaussianReal_conv_gaussianReal, add_zero, sum_insert hi]) univ fun i _ => h i
/-- The errors of the rounding of a matrix, against any weights. -/
theorem coins_below {n N : ℕ} [Nonempty (Fin N)] [Nonempty (Fin n → Fin n → Fin N)] (m : Fin n → Fin n → ℤ) (c : Fin n → Fin n → ℝ)
    {s : ℝ} (hs : ∑ i, ∑ j, c i j ^ 2 ≤ s ^ 2) :
    Below Cx (Common.unif (Fin n → Fin n → Fin N)) (fun x => ∑ i, ∑ j, c i j * slip N (m i j) (x i j))
      (gaussianReal 0 (π / 2 * s ^ 2).toNNReal) := fun φ hφ => by
  have row (i : Fin n) : Below Cx (Common.unif (Fin n → Fin N)) (fun r => ∑ j, c i j * slip N (m i j) (r j))
      (gaussianReal 0 (∑ j, (π / 2 * c i j ^ 2).toNNReal)) :=
    gaussian_sum (p := fun _ => Common.unif (Fin N)) redraws_unif (fun j k => c i j * slip N (m i j) k) _ fun j ψ hψ =>
      (slip_sign _ _ hψ).trans (sign_gaussian _ hψ)
  refine (gaussian_sum (p := fun _ => Common.unif (Fin n → Fin N)) redraws_unif
    (fun i r => ∑ j, c i j * slip N (m i j) (r j)) _ row φ hφ).trans (gaussian_mono ?_ hφ)
  have pi := pi_pos
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
  simp only [NNReal.coe_sum]
  rw [sum_congr rfl fun i _ => sum_congr rfl fun j _ => Real.coe_toNNReal _ (by positivity)]
  simp only [← mul_sum]
  gcongr

end Glaze.Game.Qty
