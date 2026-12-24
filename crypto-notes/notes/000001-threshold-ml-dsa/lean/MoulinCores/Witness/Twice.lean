import MoulinCores.Witness.Test
import MoulinCores.Proof.Table.Tails

/-! # Controls on the use of a nonce and on a false number

A nonce that is tested twice, and a verdict on a false `D`, both pass with a chance that follows the length of `c s₁`. -/
noncomputable section
namespace MoulinCores.Witness
open Common Common.Negacyclic Finset Real Tests
open scoped ENNReal

/-- The chance over the coin that the kit passes at `D'`, where `D` is the true number for the nonce `x`. -/
def passMass (k : ℕ) (s₁ : Vec 5 ℤ) (r : Cover) (known : Pieces Fp) (c : Chal) (D D' : Fp) (x : Vec 5 ℤ) : ℝ≥0∞ :=
  (coin k).toOuterMeasure {e | (Kit.mk known (pieceOf known (statistic k s₁ (nonceOf r x s₁) c) D) e).Passes k D'}
theorem passMass_le_one (k s₁ r known c D D' x) : passMass k s₁ r known c D D' x ≤ 1 := Threshold.chance_le_one _ _
theorem passMass_eq (k s₁ r known c D D' x) : passMass k s₁ r known c D D' x =
    .ofReal (chance k (coin k) known (pieceOf known (statistic k s₁ (nonceOf r x s₁) c) D) D') :=
  (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (passMass_le_one ..))).symm

theorem chance_nonneg (k E known hidden D) : 0 ≤ chance k E known hidden D := ENNReal.toReal_nonneg
theorem scale_neg' (c : Chal) (s : Vec 5 ℤ) : scale (-c) s = -scale c s := by
  funext i; simp only [scale, ringMul, Pi.neg_apply, Int.cast_id, ← sum_neg_distrib]
  exact sum_congr rfl fun e _ => by split_ifs <;> ring
theorem fit_neg {c : Chal} (h : Fit c) : Fit (-c) := by
  refine ⟨?_, by simpa using h.2.1, by simpa using h.2.2⟩
  have : mul (-c) (conj (-c)) = mul c (conj c) := by
    funext k; simp only [mul, conj, Pi.neg_apply]
    exact sum_congr rfl fun e _ => by split_ifs <;> ring
  rw [Admitted, this]; exact h.1
theorem short_neg {ν : Vec 5 ℤ} (h : ShortShift ν) : ShortShift (-ν) :=
  ⟨by simpa using h.1, size_le_iff_abs.2 fun i => by simpa using size_le_iff_abs.1 h.2 i⟩
theorem logRatio_add_neg {k : ℕ} (hk : Scale k) (ν x : Vec 5 ℤ) : logRatio k ν x + logRatio k (-ν) x = 2 * logRatio k ν 0 := by
  have := (step_mem hk).1
  simp only [logRatio, Pi.neg_apply, mul_neg, sum_neg_distrib, neg_sq, Pi.zero_apply, zero_mul, sum_const_zero, Int.cast_neg, Int.cast_zero]
  field_simp
  ring
theorem half_le_passRate {k : ℕ} (hk : Scale k) {c : Chal} (hc : Fit c) (r : Cover) (known : Pieces Fp) (D : Fp) :
    0.86 ≤ passRate k r known c D ∧ passRate k r known c D ≤ 1 := by
  obtain ⟨s0, s1⟩ := Threshold.slack_mem (k := k) r known hc D
  have l := level_mem hk; have L := circle_mem hk
  refine ⟨le_trans ?_ (add_one_le_exp _), exp_le_one_iff.2 ?_⟩ <;> nlinarith

/-! ## A nonce that is tested twice -/
/-- Two tests on one nonce, under the challenges `c` and `c'`, with two kits. -/
def twoTests (k : ℕ) (s₁ : Vec 5 ℤ) (r : Cover) (known known' : Pieces Fp) (c c' : Chal) (D D' : Fp) : PMF Prop := do
  let x ← table; let E ← coin k; let E' ← coin k
  let n := nonceOf r x s₁
  pure ((Kit.mk known (pieceOf known (statistic k s₁ n c) D) E).Passes k D ∧
    (Kit.mk known' (pieceOf known' (statistic k s₁ n c') D') E').Passes k D')
theorem twoTests_eq (k s₁ r known known' c c' D D') : twoTests k s₁ r known known' c c' D D' True =
    mean table fun x => passMass k s₁ r known c D D x * passMass k s₁ r known' c' D' D' x := by
  rw [← mean_ind_true]
  simp only [twoTests, mean_bind', mean_pure', ind_and, mean_mul, mean_mul_const, mean_ind, passMass]

/-- **Control.** Let one nonce be tested under a fit challenge `c` and again under `-c`. Both tests pass with a chance of at most
`p̄ p̄' exp(-‖c s₁‖²/9Δ²)`, up to the errors of Lemmas 3 and 4. If `c s₁ ≠ 0`, this lies under `p̄ p̄' (1 - 2^-35)`, where two fresh nonces give `p̄ p̄'`. -/
theorem tested_twice {k : ℕ} (hk : Scale k) {s₁ : Vec 5 ℤ} {c : Chal} (hc : Fit c) (hν : ShortShift (scale c s₁)) (r : Cover)
    (known known' : Pieces Fp) (D D' : Fp) :
    let b := (twoTests k s₁ r known known' c (-c) D D' True).toReal
    let p := passRate k r known c D * passRate k r known' (-c) D'
    b ≤ p * exp (-(∑ i, scale c s₁ i ^ 2 : ℤ) / (9 * stepSize k ^ 2)) * (1 + testError) ^ 2 + 2 * bits 167 ∧
      (scale c s₁ ≠ 0 → b ≤ p * (1 - 1 / 2 ^ 35)) := by
  intro b p
  obtain ⟨e0, e1⟩ := testError_mem
  have hν' : ShortShift (scale (-c) s₁) := scale_neg' c s₁ ▸ short_neg hν
  have p0 := half_le_passRate hk hc r known D; have p1 := half_le_passRate hk (fit_neg hc) r known' D'
  have e : -((∑ i, scale c s₁ i ^ 2 : ℤ) : ℝ) / (9 * stepSize k ^ 2) = 2 * logRatio k (scale c s₁) 0 := by
    have := (step_mem hk).1
    simp only [logRatio, Pi.zero_apply, zero_mul, sum_const_zero, Int.cast_zero]
    field_simp
    ring
  have pp : 0 < p := mul_pos (passRate_pos ..) (passRate_pos ..)
  have main : b ≤ p * exp (2 * logRatio k (scale c s₁) 0) * (1 + testError) ^ 2 + 2 * bits 167 := by
    have b0 := bits_pos 167
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [twoTests_eq, ENNReal.ofReal_add (by positivity) (by positivity), two_mul (bits 167), ENNReal.ofReal_add b0.le b0.le]
    refine le_trans (mean_mono table (g' := fun x => .ofReal (p * exp (2 * logRatio k (scale c s₁) 0) * (1 + testError) ^ 2) +
      (ind (logRatio k (scale c s₁) x < -farEnd k) + ind (logRatio k (scale (-c) s₁) x < -farEnd k))) fun x _ => ?_) ?_
    · have one : passMass k s₁ r known c D D x * passMass k s₁ r known' (-c) D' D' x ≤ 1 :=
        mul_le_one' (passMass_le_one ..) (passMass_le_one ..)
      by_cases f : logRatio k (scale c s₁) x < -farEnd k
      · rw [ind_pos f]; exact one.trans (le_add_left le_self_add)
      by_cases f' : logRatio k (scale (-c) s₁) x < -farEnd k
      · rw [ind_pos f']; exact one.trans (le_add_left le_add_self)
      refine le_add_right ?_
      have u := ((follows hk hc hν r x known D).2 (not_lt.1 f)).1
      have u' := ((follows hk (fit_neg hc) hν' r x known' D').2 (not_lt.1 f')).1
      rw [passMass_eq, passMass_eq, ← ENNReal.ofReal_mul (chance_nonneg ..), ← logRatio_add_neg hk _ x, ← scale_neg', exp_add]
      refine ENNReal.ofReal_le_ofReal ((mul_le_mul u u' (chance_nonneg ..) ?_).trans_eq (by simp only [p]; ring))
      have := passRate_pos k r known c D
      positivity
    · rw [mean_add, mean_add, mean_const, mean_ind, mean_ind]
      exact add_le_add le_rfl (add_le_add (far_le hk hν) (far_le hk hν'))
  refine ⟨e ▸ main, fun h => main.trans ?_⟩
  have t := logRatio_at_zero hk h
  have x1 : exp (2 * logRatio k (scale c s₁) 0) ≤ 1 - 1 / 2 ^ 34 + 1 / 2 ^ 60 := by
    refine (exp_le_exp.2 (show _ ≤ -(1 / 2 ^ 34 : ℝ) by linarith)).trans ?_
    have := Real.abs_exp_sub_one_sub_id_le (x := -(1 / 2 ^ 34)) (by norm_num [abs_le])
    have := (abs_le.1 this).2
    norm_num at this ⊢; linarith
  have x2 : (1 + testError) ^ 2 ≤ 1 + 1 / 2 ^ 39 := by nlinarith
  have x3 : bits 167 ≤ 1 / 2 ^ 60 := bits_le 60 (by norm_num)
  have x4 : 0.7 ≤ p := by simp only [p]; nlinarith
  have x5 : exp (2 * logRatio k (scale c s₁) 0) * (1 + testError) ^ 2 ≤ (1 - 1 / 2 ^ 34 + 1 / 2 ^ 60) * (1 + 1 / 2 ^ 39) :=
    mul_le_mul x1 x2 (by positivity) (by norm_num)
  rw [mul_assoc]
  nlinarith

/-! ## A verdict on a false number -/
theorem table_neg (x : Vec 5 ℤ) : table (-x) = table x := by simp only [table_real, Pi.neg_apply, mass_neg]
/-- Half of the nonces or more lie on the side of the shift. -/
theorem half_side (ν : Vec 5 ℤ) : 2⁻¹ ≤ mean table fun x => ind (0 ≤ ∑ i, x i * ν i) := by
  have e : (mean table fun x => ind (0 ≤ ∑ i, x i * ν i)) = mean table fun x => ind (∑ i, x i * ν i ≤ 0) := by
    unfold mean
    rw [← (Equiv.neg (Vec 5 ℤ)).tsum_eq]
    simp only [Equiv.neg_apply, table_neg, Pi.neg_apply, neg_mul, sum_neg_distrib, neg_nonneg]
  have h : (1 : ℝ≥0∞) ≤ (mean table fun x => ind (0 ≤ ∑ i, x i * ν i)) + mean table fun x => ind (∑ i, x i * ν i ≤ 0) := by
    rw [← mean_add]
    refine le_mean _ fun x _ => ?_
    rcases le_total 0 (∑ i, x i * ν i) with h | h
    · rw [ind_pos h]; exact le_self_add
    · rw [ind_pos h]; exact le_add_self
  rw [← e, ← two_mul] at h
  rwa [ENNReal.inv_le_iff_le_mul (by simp) (by simp)]

/-- The size `t` of the log-ratio at the nonce zero. -/
theorem side_tilt {k : ℕ} (hk : Scale k) {ν : Vec 5 ℤ} (hν : ShortShift ν) (h : 49 ≤ ∑ i, ν i ^ 2) : ∃ t : ℝ, 2e-9 ≤ t ∧ t ≤ 1e-4 ∧
    ((∑ i, ν i ^ 2 : ℤ) : ℝ) / (40 * stepSize k ^ 2) = 0.45 * t ∧ ∀ x : Vec 5 ℤ, 0 ≤ ∑ i, x i * ν i → logRatio k ν x ≤ -t := by
  obtain ⟨s0, s1⟩ := step_mem hk
  have S0 : (49 : ℝ) ≤ (∑ i, ν i ^ 2 : ℤ) := by exact_mod_cast h
  have S1 : ((∑ i, ν i ^ 2 : ℤ) : ℝ) ≤ 843 ^ 2 := by exact_mod_cast hν.1
  clear h hν
  have a : stepSize k ^ 2 ≤ 30691 ^ 2 := by gcongr
  have b : 20460 ^ 2 ≤ stepSize k ^ 2 := by gcongr
  refine ⟨(∑ i, ν i ^ 2 : ℤ) / (18 * stepSize k ^ 2), ?_, ?_, ?_, fun x hx => ?_⟩
  · generalize ((∑ i, ν i ^ 2 : ℤ) : ℝ) = S at S0 S1
    rw [le_div_iff₀ (by positivity)]; linarith
  · generalize ((∑ i, ν i ^ 2 : ℤ) : ℝ) = S at S0 S1
    rw [div_le_iff₀ (by positivity)]; linarith
  · generalize ((∑ i, ν i ^ 2 : ℤ) : ℝ) = S
    field_simp; ring
  · have I0 : (0 : ℝ) ≤ (∑ i, x i * ν i : ℤ) := by exact_mod_cast hx
    clear hx
    rw [logRatio, ← neg_div]
    generalize ((∑ i, ν i ^ 2 : ℤ) : ℝ) = S at S0 S1
    generalize ((∑ i, x i * ν i : ℤ) : ℝ) = I at I0
    have : 0 ≤ stepSize k * I := by positivity
    gcongr
    linarith

/-- The level that is left, as a share of the circle, if the first cell moves back by `m` cells. -/
def leftLevel (k : ℕ) (r : Cover) (known : Pieces Fp) (c : Chal) (D : Fp) (m : ℕ) : ℝ := slack k r known c D + level k / circle k - m / 64

/-- **Control.** Let the verdict be read at a false number `D'` whose first cell lies `m` cells before that of the true number `D`, and let the level
that is left lie just under zero. This is a premise on `D` and `m`, which about `2^-32` of the true numbers meet, so the adversary must wait for
such a number. Under a key with `c s₁ = 0` the verdict then always passes. Under a key with `‖c s₁‖² ≥ 49` it passes with a chance of at most `1 - ‖c s₁‖²/40Δ²` over the nonce and the coin. -/
theorem false_number {k : ℕ} (hk : Scale k) {s₁ : Vec 5 ℤ} {c : Chal} (hc : Fit c) (hν : ShortShift (scale c s₁)) (r : Cover)
    (known : Pieces Fp) {D D' : Fp} {m : ℕ} (cells : (firstCell k D' + m - firstCell k D) % 64 = 0)
    (lo : -(1 / 2 ^ 38) ≤ leftLevel k r known c D m) (hi : leftLevel k r known c D m ≤ -3e-13) :
    (scale c s₁ = 0 → mean table (passMass k s₁ r known c D D') = 1) ∧ (49 ≤ ∑ i, scale c s₁ i ^ 2 →
      mean table (passMass k s₁ r known c D D') ≤ .ofReal (1 - (∑ i, scale c s₁ i ^ 2 : ℤ) / (40 * stepSize k ^ 2))) := by
  have L0 := Threshold.circle_pos hk; have L1 := Threshold.circle_le hk
  have L2 : 0.47 ≤ circle k := by rcases hk with rfl | rfl | rfl <;> norm_num [circle, stepSize]
  have thr (x) : ∃ (y : ℤ) (δ : ℝ), |δ| ≤ 2.95e-13 ∧ (y : ℝ) / 2 ^ 41 = leftLevel k r known c D m - logRatio k (scale c s₁) x / circle k + δ ∧
      passMass k s₁ r known c D D' x = .ofReal ((coin k).toOuterMeasure {e | ((e : ℤ) - y) % 2 ^ 41 < 33 * 2 ^ 35}).toReal := by
    obtain ⟨y, δ, hδ, e, hb⟩ := moved_threshold hk hc hν r x known m cells
    exact ⟨y, δ, hδ, by rw [e, leftLevel]; ring, by rw [passMass_eq, hb]⟩
  constructor
  · intro h
    rw [mean_congr table (g' := fun _ => 1) fun x _ => ?_, mean_const]
    obtain ⟨y, δ, hδ, e, hb⟩ := thr x
    rw [h, logRatio_zero, zero_div, sub_zero] at e
    have hd := abs_le.1 hδ
    have y0 : y ≤ 0 := by
      have : (y : ℝ) ≤ 0 := by linarith
      exact_mod_cast this
    have y1 : -(63 * 2 ^ 29) < y := by
      have : -(63 * 2 ^ 29 : ℝ) < y := by linarith
      exact_mod_cast this
    rw [hb, window_eq hk y1 (by omega), (Threshold.tail_at coinTail hk (y := y) (by omega)).2.2 y0, ENNReal.ofReal_one]
  · intro h
    obtain ⟨s0, s1⟩ := step_mem hk
    obtain ⟨t, t0, t1, et, side⟩ := side_tilt hk hν h
    clear h
    have key (x : Vec 5 ℤ) : passMass k s₁ r known c D D' x + .ofReal (0.95 * t) * ind (0 ≤ ∑ i, x i * scale c s₁ i) ≤
        1 + ind (logRatio k (scale c s₁) x < -farEnd k) := by
      by_cases f : logRatio k (scale c s₁) x < -farEnd k
      · rw [ind_pos f]
        exact add_le_add (passMass_le_one ..) (mul_le_one' (ENNReal.ofReal_le_one.2 (by linarith)) (ind_le_one _))
      by_cases hx : 0 ≤ ∑ i, x i * scale c s₁ i
      swap
      · rw [ind_neg hx, mul_zero, add_zero]; exact (passMass_le_one ..).trans le_self_add
      obtain ⟨y, δ, hδ, e, hb⟩ := thr x
      have hθ := side x hx
      rw [ind_pos hx]
      clear hx side thr hν
      have b16 := bits_pos 16; have l := level_mem hk
      rw [farEnd, not_lt] at f
      generalize logRatio k (scale c s₁) x = θ at e f hθ ⊢
      have hd := abs_le.1 hδ
      have e' : (y : ℝ) / 2 ^ 41 * circle k = (leftLevel k r known c D m + δ) * circle k - θ := by rw [e]; field_simp; ring
      have y0 : 0.99 * t ≤ (y : ℝ) / 2 ^ 41 * circle k := by rw [e']; nlinarith
      have y1 : -(63 * 2 ^ 29) < y := by
        have : 0 * circle k < (y : ℝ) / 2 ^ 41 * circle k := by linarith
        have := lt_of_mul_lt_mul_right this L0.le
        have : -(63 * 2 ^ 29 : ℝ) < y := by linarith
        exact_mod_cast this
      have y2 : y < 31 * 2 ^ 35 := by
        have : (y : ℝ) / 2 ^ 41 * circle k < 31 / 64 * circle k := by rw [e']; nlinarith
        have := lt_of_mul_lt_mul_right this L0.le
        have : (y : ℝ) < 31 * 2 ^ 35 := by linarith
        exact_mod_cast this
      have u := (Threshold.tail_at coinTail hk (y := y) (by omega)).1
      have x1 : exp (-(y / 2 ^ 41 * circle k)) ≤ 1 - 0.98 * t := by
        refine (exp_le_exp.2 (neg_le_neg y0)).trans ?_
        have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := -(0.99 * t)) (by rw [abs_le]; constructor <;> linarith))).2
        nlinarith
      rw [hb, window_eq hk y1 y2, mul_one, ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by linarith)]
      refine le_add_right (ENNReal.ofReal_le_one.2 ?_)
      have := exp_pos (-(y / 2 ^ 41 * circle k))
      nlinarith
    have all := mean_mono table fun x _ => key x
    rw [mean_add, mean_add, mean_mul, mean_const, mean_ind table fun x => logRatio k (scale c s₁) x < -farEnd k] at all
    have b : bits 167 ≤ 1 / 2 ^ 60 := bits_le 60 (by norm_num)
    have all : mean table (passMass k s₁ r known c D D') + .ofReal (0.95 * t) * 2⁻¹ ≤ 1 + .ofReal (bits 167) :=
      le_trans (add_le_add le_rfl (mul_le_mul_right (half_side _) _)) (all.trans (add_le_add le_rfl (far_le hk hν)))
    have two : (2⁻¹ : ℝ≥0∞) = .ofReal (1 / 2) := by rw [ENNReal.ofReal_div_of_pos two_pos]; simp
    rw [two, ← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (bits_pos _).le] at all
    refine (ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top all).trans ?_
    rw [← ENNReal.ofReal_sub _ (by linarith), et]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Witness.** With no known pieces, the true number 330 and a false number near `0.82 P` meet the premises of `false_number` at each scale. -/
theorem false_number_met {k : ℕ} (hk : Scale k) (c : Chal) :
    (firstCell k (297000000000000 : ℕ) + (12 : ℕ) - firstCell k (330 : ℕ)) % 64 = 0 ∧
      -(1 / 2 ^ 38) ≤ leftLevel k ⟨0, 0⟩ 0 c (330 : ℕ) 12 ∧ leftLevel k ⟨0, 0⟩ 0 c (330 : ℕ) 12 ≤ -3e-13 := by
  have l : level k / circle k = 22887.45 / 131072 := by rcases hk with rfl | rfl | rfl <;> norm_num [level, circle, stepSize]
  have v (n : ℕ) (h : n < prime) : ((n : Fp).val : ℝ) = n := by rw [ZMod.val_cast_of_lt h]
  have a : firstCell k (297000000000000 : ℕ) = 64 := by
    rw [firstCell, l, v _ (by norm_num [prime]), Int.ceil_eq_iff]; norm_num [prime]
  have b : firstCell k (330 : ℕ) = 12 := by
    rw [firstCell, l, v _ (by norm_num [prime]), Int.ceil_eq_iff]; norm_num [prime]
  have u : up 0 = 0 := by simp [up]
  have e : leftLevel k ⟨0, 0⟩ 0 c (330 : ℕ) 12 = 1 / 2 ^ 42 - 330 / prime := by
    simp only [leftLevel, slack, b, v _ (show 330 < prime by norm_num [prime]), Pi.zero_apply, u, ZMod.val_zero, Nat.cast_zero, mul_zero,
      zero_div, sub_zero, sum_const_zero, add_zero, Int.fract_zero]
    push_cast
    ring
  rw [a, b, e]
  norm_num [prime]

end MoulinCores.Witness
