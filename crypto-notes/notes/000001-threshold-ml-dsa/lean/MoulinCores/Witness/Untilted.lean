import MoulinCores.Witness.Twice
import MoulinCores.Proof.Gauss
import Common.Tools.Renyi

/-! # Control: a response with no tilt leans along its shift

The test tilts the nonce, and the tilt cancels the shift `c s₁` of the response. With a coin that ignores the nonce the shift stays, and the
moment of order 2 against the test by a coin passes the bound that the proof has for one test. -/
noncomputable section
namespace MoulinCores.Witness
open Common Common.Gauss Finset Real
open scoped ENNReal

/-- The inequality of Cauchy and Schwarz for a moment of order 2. -/
theorem mean_sq_le {β : Type} (R I : PMF β) (g : β → ℝ≥0∞) (fin : renyi 2 R I ≠ ⊤) :
    mean R g ^ 2 ≤ renyi 2 R I * mean I fun b => g b ^ 2 := by
  have sup := support_subset_of_renyi (a := 2) (by norm_num) fin
  have h := holder (fun b => R b ^ (2 : ℝ) / I b ^ (2 - 1 : ℝ)) (fun b => I b * g b ^ 2) (θ := 1 / 2) (by norm_num) (by norm_num)
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)] at h
  have : mean R g ≤ (renyi 2 R I * mean I fun b => g b ^ 2) ^ (1 / 2 : ℝ) := by
    refine le_trans (ENNReal.tsum_le_tsum fun b => ?_) h
    by_cases z : R b = 0
    · simp [z]
    have i0 : I b ≠ 0 := sup z
    rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), show (2 - 1 : ℝ) = 1 by norm_num, ENNReal.rpow_one, ← mul_assoc,
      ENNReal.div_mul_cancel i0 (I.apply_ne_top b), ENNReal.rpow_two, ← mul_pow, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]
    norm_num
  calc _ ≤ ((renyi 2 R I * mean I fun b => g b ^ 2) ^ (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left' this 2
    _ = _ := by rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]; norm_num

section Lean
variable {k : ℕ} (ν : Vec 5 ℤ) (o : Vec 5 ℝ)
/-- `exp(l ⟨ν, z - o⟩)`, whose mean shows how far `z` leans along `ν`. -/
def lean (l : ℝ) (z : Vec 5 ℤ) : ℝ≥0∞ := .ofReal (exp (l * ∑ i, ν i * (z i - o i)))
theorem lean_prod (l : ℝ) (z : Vec 5 ℤ) : lean ν o l z = ∏ i, .ofReal (exp (l * ν i * (z i - o i))) := by
  rw [lean, ← ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le, ← exp_sum, mul_sum]; simp only [mul_assoc]
theorem lean_sq (l : ℝ) (z : Vec 5 ℤ) : lean ν o l z ^ 2 = lean ν o (2 * l) z := by
  rw [lean, lean, ← ENNReal.ofReal_pow (exp_pos _).le, ← exp_nat_mul, mul_assoc]; norm_num
theorem lean_add (l : ℝ) (z : Vec 5 ℤ) : lean ν o l (z + ν) = .ofReal (exp (l * (∑ i, ν i ^ 2 : ℤ))) * lean ν o l z := by
  rw [lean, lean, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, ← mul_add, Int.cast_sum, ← sum_add_distrib]
  refine congrArg (fun y => ENNReal.ofReal (exp (l * y))) (sum_congr rfl fun i _ => ?_)
  simp only [Pi.add_apply]; push_cast; ring
theorem width_ge (hk : Scale k) : 3 ≤ √(smoothing k) := le_sqrt_of_sq_le (by linarith [smoothing_ge hk])
theorem place_eq (l u : ℝ) (x : ℤ) (s : ℝ) : mean (gauss s (stepSize k * x + u)) (fun z => .ofReal (exp (l * (z - u)))) =
    .ofReal (exp (l * stepSize k * x)) * mean (gauss s (stepSize k * x + u)) fun z => .ofReal (exp (l * (z - (stepSize k * x + u)))) := by
  rw [← mean_mul]
  refine congrArg _ (funext fun z => ?_)
  rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]; congr 2; ring
theorem mean_lean (l : ℝ) : mean table (fun x => mean (smoothed k o x) (lean ν o l)) = ∏ i, mean entry fun x =>
    mean (gauss √(smoothing k) (stepSize k * x + o i)) fun z => .ofReal (exp (l * ν i * (z - o i))) := by
  rw [← mean_table_prod]
  refine congrArg _ (funext fun x => ?_)
  rw [funext (lean_prod ν o l), smoothed]
  exact mean_each_prod _ fun i (z : ℤ) => .ofReal (exp (l * ν i * (z - o i)))
/-- The smoothed table leans no further than a normal variable of variance `10.7 Δ²`. -/
theorem lean_le (hk : Scale k) (l : ℝ) : mean table (fun x => mean (smoothed k o x) (lean ν o l)) ≤
    slight * .ofReal (exp (l ^ 2 * (10.7 * stepSize k ^ 2) / 2 * (∑ i, ν i ^ 2 : ℤ))) := by
  have d := delta_lt_one (a := 3) (by norm_num); have d0 := delta_nonneg 3
  rw [mean_lean, Int.cast_sum, mul_sum, exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le]
  refine le_trans (prod_le_prod' (g := fun i => ripple * .ofReal (exp (l ^ 2 * (10.7 * stepSize k ^ 2) / 2 * (ν i ^ 2 : ℤ)))) fun i _ => ?_) ?_
  · refine le_trans (mean_mono _ (g' := fun x => .ofReal (exp (l * ν i * stepSize k * x)) *
      (ripple * .ofReal (exp ((l * ν i) ^ 2 * smoothing k / 2)))) fun x _ => ?_) ?_
    · rw [place_eq]
      refine mul_le_mul_right ((mgf_le_centre (by norm_num) (width_ge hk) _ _).trans_eq ?_) _
      rw [ENNReal.ofReal_mul (div_nonneg (by linarith) (by linarith)), sq_sqrt (by linarith [smoothing_ge hk]), ripple]
    · rw [mean_mul_const, mul_left_comm]
      refine mul_le_mul_right ((mul_le_mul_left (entry_mgf _) _).trans_eq ?_) _
      rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add, smoothing]; congr 2; push_cast; ring
  · rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    exact mul_le_mul_left (ripple_pow_le (by norm_num)) _
/-- It leans no less than a point at its centre. -/
theorem le_lean (hk : Scale k) (l : ℝ) : 1 ≤ slight * mean table fun x => mean (smoothed k o x) (lean ν o l) := by
  have d := delta_lt_one (a := 3) (by norm_num); have d0 := delta_nonneg 3
  have s0 : √(smoothing k) ≠ 0 := by linarith [width_ge hk]
  rw [mean_lean]
  refine le_trans ?_ (mul_le_mul_left (ripple_pow_le (n := Fintype.card (Fin (5 * 256))) (by norm_num)) _)
  rw [← card_univ, ← prod_const, ← prod_mul_distrib]
  refine one_le_prod' fun i _ => ?_
  rw [← mean_mul]
  refine le_trans ?_ (mean_mono entry (g := fun x : ℤ => .ofReal (exp (l * ν i * stepSize k * x))) fun x _ => ?_)
  · rw [mean_exp_symm _ fun x => by rw [entry_apply, entry_apply, mass_neg]]; exact le_self_add
  · rw [place_eq, mul_left_comm, mgf_eq s0, ripple, ← ENNReal.ofReal_mul (div_nonneg (by linarith) (by linarith))]
    refine le_mul_of_one_le_right' (ENNReal.one_le_ofReal.2 ?_)
    have h := theta_div_le (a := 3) (by norm_num) (width_ge hk) (stepSize k * x + o i) (stepSize k * x + o i + l * ν i * √(smoothing k) ^ 2)
    have a := theta_pos' s0 (stepSize k * x + o i); have b := theta_pos' s0 (stepSize k * x + o i + l * ν i * √(smoothing k) ^ 2)
    have e : 1 ≤ exp ((l * ν i) ^ 2 * √(smoothing k) ^ 2 / 2) := one_le_exp (by positivity)
    rw [div_le_iff₀ b] at h
    rw [← mul_div_assoc, le_div_iff₀ a]
    have : 0 ≤ (1 + delta 3) / (1 - delta 3) := div_nonneg (by linarith) (by linarith)
    nlinarith [mul_nonneg this b.le]
end Lean

/-- A test by a coin with the chance `p̄` that ignores the nonce. A pass gives the smoothed nonce plus the shift. -/
def untilted (k : ℕ) (s₁ : Vec 5 ℤ) (r : Cover) (known : Pieces Fp) (c : Chal) (D : Fp) (o : Vec 5 ℝ) : PMF (Option (Vec 5 ℤ)) := do
  let x ← table
  if ← biased (.ofReal (passRate k r known c D)) then (fun z => some (z + scale c s₁)) <$> smoothed k o x else pure none

theorem loss_two {k : ℕ} (hk : Scale k) : exp (2 * loss k 2) ≤ 1 + 1 / 2 ^ 60 := by
  have t := Tests.topRate_mem hk
  have n := Tests.loss_nonneg hk (α := 2) (by norm_num)
  have a : bits 81.5 ≤ 1 / 2 ^ 81 := Tests.bits_le 81 (by norm_num)
  have b : bits 68.7 ≤ 1 / 2 ^ 68 := Tests.bits_le 68 (by norm_num)
  have b' : bits 69.5 ≤ 1 / 2 ^ 68 := Tests.bits_le 68 (by norm_num)
  have b'' : bits 100 ≤ 1 / 2 ^ 68 := Tests.bits_le 68 (by norm_num)
  have e := testError_mem
  have w0 : 0 ≤ Tests.wholeError := by
    have := bits_pos 69.5; have := bits_pos 68.7; have := bits_pos 100
    unfold Tests.wholeError; linarith
  have w1 : Tests.wholeError ≤ 1 / 2 ^ 40 := by unfold Tests.wholeError; linarith
  have w2 : Tests.wholeError ^ 2 ≤ (1 / 2 ^ 40) ^ 2 := by gcongr
  have q : Tests.topRate k / (2 * (1 - Tests.topRate k)) ≤ 7 := by rw [div_le_iff₀ (by linarith)]; linarith
  have q0 : 0 ≤ Tests.topRate k / (2 * (1 - Tests.topRate k)) := div_nonneg (by linarith) (by linarith)
  have : loss k 2 ≤ 1 / 2 ^ 66 := by rw [Tests.loss_eq]; nlinarith [sq_nonneg Tests.wholeError]
  have h := (abs_le.1 (Real.abs_exp_sub_one_le (x := 2 * loss k 2) (by rw [abs_le]; constructor <;> linarith))).2
  rw [abs_of_nonneg (by linarith)] at h
  linarith

theorem numbers_fail {p u A B K : ℝ} (p0 : 0.86 ≤ p) (p1 : p ≤ 1) (u0 : 5e-11 ≤ u) (u1 : u ≤ 1e-4) (K1 : K ≤ 1 + 1 / 2 ^ 60)
    (hA : 1 - p + p * (exp u / (1 + 1 / 2 ^ 200)) ≤ A) (hB : B ≤ 1 - p + p * ((1 + 1 / 2 ^ 200) * exp (1.07 * u))) (B0 : 0 ≤ B) :
    K * B < A ^ 2 := by
  have a := add_one_le_exp u
  have b := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := 1.07 * u) (by rw [abs_le]; constructor <;> linarith))).2
  have a1 : 1 + 0.99 * u ≤ exp u / (1 + 1 / 2 ^ 200) := by rw [le_div_iff₀ (by norm_num)]; nlinarith
  have b1 : (1 + 1 / 2 ^ 200) * exp (1.07 * u) ≤ 1 + 1.08 * u := by nlinarith
  have a2 : 1 + 0.99 * (p * u) ≤ A := by nlinarith
  have b2 : B ≤ 1 + 1.08 * (p * u) := by nlinarith
  have t0 : 4e-11 ≤ p * u := by nlinarith
  have t1 : p * u ≤ 1e-4 := by nlinarith
  generalize p * u = t at a2 b2 t0 t1
  nlinarith

/-- **Control.** Let the coin ignore the nonce. For each scale, fit challenge and key with a short shift `c s₁ ≠ 0`, and for all public values, the
moment of order 2 against the test by a coin passes `exp(2 Λ₂)`, the bound of the proof for one true test. -/
theorem no_tilt {k : ℕ} (hk : Scale k) {s₁ : Vec 5 ℤ} {c : Chal} (hc : Fit c) (hν : ShortShift (scale c s₁)) (h0 : scale c s₁ ≠ 0)
    (r : Cover) (known : Pieces Fp) (D : Fp) (o : Vec 5 ℝ) :
    .ofReal (exp (2 * loss k 2)) < renyi 2 (untilted k s₁ r known c D o) (coinTest k r known c D o) := by
  by_contra n
  rw [not_lt] at n
  obtain ⟨p0, p1⟩ := half_le_passRate hk hc r known D
  obtain ⟨s0, s1⟩ := step_mem hk
  let l : ℝ := 1 / (20 * stepSize k ^ 2)
  let g : Option (Vec 5 ℤ) → ℝ≥0∞ := fun y => y.elim 1 (lean (scale c s₁) o l)
  have cs := (mean_sq_le _ _ g (ne_top_of_le_ne_top ENNReal.ofReal_ne_top n)).trans (mul_le_mul_left n _)
  have m : min (ENNReal.ofReal (passRate k r known c D)) 1 = .ofReal (passRate k r known c D) := min_eq_left (ENNReal.ofReal_le_one.2 p1)
  have m' : 1 - ENNReal.ofReal (passRate k r known c D) = .ofReal (1 - passRate k r known c D) := by
    rw [ENNReal.ofReal_sub _ (by linarith), ENNReal.ofReal_one]
  have eR : mean (untilted k s₁ r known c D o) g = .ofReal (passRate k r known c D) * (.ofReal (exp (l * (∑ i, scale c s₁ i ^ 2 : ℤ))) *
      mean table fun x => mean (smoothed k o x) (lean (scale c s₁) o l)) + .ofReal (1 - passRate k r known c D) := by
    simp only [untilted, mean_bind', mean_biased, m, m', if_true, Bool.false_eq_true, if_false, mean_map', mean_pure', g, Option.elim, lean_add,
      mean_mul, mean_add, mul_one, mean_const]
  have eI : (mean (coinTest k r known c D o) fun y => g y ^ 2) = .ofReal (passRate k r known c D) *
      (mean table fun x => mean (smoothed k o x) (lean (scale c s₁) o (2 * l))) + .ofReal (1 - passRate k r known c D) := by
    simp only [coinTest, mean_bind', mean_biased, m, m', if_true, Bool.false_eq_true, if_false, mean_map', mean_pure', g, Option.elim, lean_sq,
      one_pow, mul_one]
  rw [eR, eI] at cs
  have lo := le_lean (scale c s₁) o hk l
  have hi := lean_le (scale c s₁) o hk (2 * l)
  have t := logRatio_at_zero hk h0
  have S1 : ((∑ i, scale c s₁ i ^ 2 : ℤ) : ℝ) ≤ 843 ^ 2 := by exact_mod_cast hν.1
  have S0 : (1 : ℝ) ≤ (∑ i, scale c s₁ i ^ 2 : ℤ) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
    have : 1 ≤ ∑ i, scale c s₁ i ^ 2 := le_trans (by have : scale c s₁ i ≠ 0 := hi; nlinarith [sq_pos_of_ne_zero this])
      (single_le_sum (f := fun i => scale c s₁ i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i))
    exact_mod_cast this
  clear eR eI n t h0 hν m m'
  generalize ((∑ i, scale c s₁ i ^ 2 : ℤ) : ℝ) = S at cs hi S0 S1
  generalize (mean table fun x => mean (smoothed k o x) (lean (scale c s₁) o l)) = M at cs lo
  generalize (mean table fun x => mean (smoothed k o x) (lean (scale c s₁) o (2 * l))) = M' at cs hi
  generalize passRate k r known c D = p at cs p0 p1
  have b : bits 200 = 1 / 2 ^ 200 := by exact_mod_cast bits_nat 200
  have e : (2 * l) ^ 2 * (10.7 * stepSize k ^ 2) / 2 * S = 1.07 * (l * S) := by simp only [l]; field_simp; ring
  rw [e, slight, b, ← ENNReal.ofReal_mul (by norm_num)] at hi
  rw [slight, b] at lo
  have lo' : ENNReal.ofReal (exp (l * S) / (1 + 1 / 2 ^ 200)) ≤ .ofReal (exp (l * S)) * M := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.div_le_iff (by norm_num) (by simp), mul_assoc, mul_comm M]
    exact le_mul_of_one_le_right' lo
  have all := le_trans (pow_le_pow_left' (add_le_add (mul_le_mul_right lo' _) le_rfl) 2)
    (cs.trans (mul_le_mul_right (add_le_add (mul_le_mul_right hi _) le_rfl) _))
  have q0 : 0 ≤ 1 - p := by linarith
  have q1 : 0 ≤ p := by linarith
  rw [← ENNReal.ofReal_mul q1, ← ENNReal.ofReal_mul q1, ← ENNReal.ofReal_add (by positivity) q0, ← ENNReal.ofReal_add (by positivity) q0,
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (exp_pos _).le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at all
  have a : stepSize k ^ 2 ≤ 30691 ^ 2 := by gcongr
  have a' : 20460 ^ 2 ≤ stepSize k ^ 2 := by gcongr
  have u0 : 5e-11 ≤ l * S := by simp only [l]; rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
  have u1 : l * S ≤ 1e-4 := by simp only [l]; rw [one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]; linarith
  exact absurd all (not_le.2 (numbers_fail p0 p1 u0 u1 (loss_two hk) (add_comm _ _).le (add_comm _ _).le (by positivity)))

end MoulinCores.Witness
