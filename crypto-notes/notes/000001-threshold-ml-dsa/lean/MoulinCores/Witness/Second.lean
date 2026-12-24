import MoulinCores.Witness.Untilted
import MoulinCores.Witness.Shifts

/-! # Control: a nonce that serves after a pass gives a response that leans

A pass tilts the nonce. A second test under `-c` undoes this tilt and has none left for its own shift, so the second response keeps it. The file
ends with witnesses for the premises of the lemmas on the test and of their controls. -/
noncomputable section
namespace MoulinCores.Witness
open Common Common.Gauss Finset Real
open scoped ENNReal

/-- Two tests on one nonce, under `c` and then `-c`. If both pass, the second gives the smoothed nonce plus its shift `-c s₁`. -/
def secondResponse (k : ℕ) (s₁ : Vec 5 ℤ) (r : Cover) (known known' : Pieces Fp) (c : Chal) (D D' : Fp) (o : Vec 5 ℝ) :
    PMF (Option (Vec 5 ℤ)) := open Classical in do
  let x ← table; let E ← coin k; let E' ← coin k
  let n := nonceOf r x s₁
  if (Kit.mk known (pieceOf known (statistic k s₁ n c) D) E).Passes k D ∧
      (Kit.mk known' (pieceOf known' (statistic k s₁ n (-c)) D') E').Passes k D' then
    (fun z => some (z + scale (-c) s₁)) <$> smoothed k o x
  else pure none

theorem mean_second (k s₁ r known known' c D D' o) (g : Vec 5 ℤ → ℝ≥0∞) :
    mean (secondResponse k s₁ r known known' c D D' o) (·.elim 0 g) = mean table fun x =>
      passMass k s₁ r known c D D x * passMass k s₁ r known' (-c) D' D' x * mean (smoothed k o x) fun z => g (z + scale (-c) s₁) := by
  have e (P : Prop) [Decidable P] (a : PMF (Option (Vec 5 ℤ))) :
      mean (if P then a else pure none) (·.elim 0 g) = ind P * mean a (·.elim 0 g) := by
    split_ifs with h
    · rw [ind_pos h, one_mul]
    · rw [ind_neg h, zero_mul, mean_pure']; rfl
  simp only [secondResponse, mean_bind', e, ind_and, mean_map', Option.elim_some, mean_mul_const, mean_mul, mean_ind, passMass]

/-- The log-ratio rarely passes the level. -/
theorem top_le {k : ℕ} (hk : Scale k) {ν : Vec 5 ℤ} (h : ShortShift ν) :
    mean table (fun x => ind (level k - bits 16 < logRatio k ν x)) ≤ .ofReal (1 / 2 ^ 58) := by
  have k0 : (320 : ℝ) ≤ k := Threshold.scale_pos hk
  have c := chernoff table (fun x => logRatio k ν x) (l := 2 * k) (T := level k - bits 16) (by linarith)
    (table_mgf hk h (s := 2 * k) (by nlinarith))
  refine le_trans (mean_ind_mono _ fun x _ hx => hx.le) (le_trans (by simpa only [mean_ind] using c) (ENNReal.ofReal_le_ofReal ?_))
  refine (exp_le_bits (x := 58) (by norm_num) ?_).trans (Tests.bits_le 58 (by norm_num))
  rcases hk with rfl | rfl | rfl <;> norm_num [spread, level, stepSize, bits_sixteen]

theorem mul_ind_le (a : ℝ≥0∞) (P : Prop) : a * ind P ≤ (2 ^ 29)⁻¹ * a ^ 2 + 2 ^ 29 * ind P := by
  by_cases h : P
  · rw [ind_pos h, mul_one, mul_one]
    rcases le_total a (2 ^ 29) with l | l
    · exact l.trans le_add_self
    · refine le_add_right ?_
      rw [sq, ← mul_assoc]
      exact le_mul_of_one_le_left' ((ENNReal.inv_mul_cancel (a := 2 ^ 29) (by simp) (by simp)).ge.trans (mul_le_mul_right l _))
  · simp [ind_neg h]

theorem tilt_zero_ge {k : ℕ} (hk : Scale k) {ν : Vec 5 ℤ} (hν : ShortShift ν) : -2e-4 ≤ 2 * logRatio k ν 0 := by
  have S1 : ((∑ i, ν i ^ 2 : ℤ) : ℝ) ≤ 843 ^ 2 := by exact_mod_cast hν.1
  have s0 := (step_mem hk).1
  simp only [logRatio, Pi.zero_apply, zero_mul, sum_const_zero, Int.cast_zero, mul_zero, zero_add]
  clear hν
  generalize ((∑ i, ν i ^ 2 : ℤ) : ℝ) = S at S1
  have : 20460 ^ 2 ≤ stepSize k ^ 2 := by gcongr
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]; linarith
theorem both_ge {p p' θ : ℝ} (h : 0.86 ≤ p) (h' : 0.86 ≤ p') (t : -2e-4 ≤ θ) : 0.7 ≤ p * p' * exp θ := by
  have := add_one_le_exp θ
  have : 0.73 ≤ p * p' := by nlinarith
  nlinarith

theorem second_numbers {P u e M b A : ℝ} (P0 : 0.7 ≤ P) (u0 : 5e-7 ≤ u) (e0 : 0 ≤ e) (e1 : e ≤ 1 / 2 ^ 41) (M0 : 0.99 ≤ M)
    (hb : b ≤ P * (1 + e) ^ 2 + 1 / 2 ^ 59) (u1 : u ≤ 1e-4) (hA : exp u * (P * (1 - e) ^ 2 * (M - 1 / 2 ^ 26)) ≤ A) :
    (1 + 0.8 * u) * (M * b) ≤ A := by
  have a := add_one_le_exp u
  have h1 : 1 - 1 / 2 ^ 40 ≤ (1 - e) ^ 2 := by nlinarith
  have h2 : (1 + e) ^ 2 ≤ 1 + 1 / 2 ^ 39 := by nlinarith
  have h3 : b ≤ P * (1 + 1 / 2 ^ 38) := by nlinarith
  have h4 : M * (1 - 1 / 2 ^ 25) ≤ M - 1 / 2 ^ 26 := by nlinarith
  have h5 : P * (1 - 1 / 2 ^ 40) * (M * (1 - 1 / 2 ^ 25)) ≤ P * (1 - e) ^ 2 * (M - 1 / 2 ^ 26) := by gcongr
  have h6 : (u + 1) * (P * (1 - 1 / 2 ^ 40) * (M * (1 - 1 / 2 ^ 25))) ≤ A := le_trans (mul_le_mul a h5 (by positivity) (exp_pos _).le) hA
  have h7 : (1 + 0.8 * u) * (M * b) ≤ (1 + 0.8 * u) * (M * (P * (1 + 1 / 2 ^ 38))) := by gcongr
  have h8 : (1 + 0.8 * u) * (1 + 1 / 2 ^ 38) ≤ (u + 1) * ((1 - 1 / 2 ^ 40) * (1 - 1 / 2 ^ 25)) := by nlinarith
  have h9 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ P * M by positivity)
  nlinarith

theorem half_numbers {P e : ℝ} (P0 : 0.7 ≤ P) (e0 : 0 ≤ e) (e1 : e ≤ 1 / 2 ^ 41) :
    0 ≤ P * (1 - e) ^ 2 ∧ 1 / 2 ≤ P * (1 - e) ^ 2 * (1 - 1 / 2 ^ 56) := by
  have h1 : 0.99 ≤ (1 - e) ^ 2 := by nlinarith
  have h2 : 0.69 ≤ P * (1 - e) ^ 2 := by nlinarith
  exact ⟨by linarith, by nlinarith⟩

/-- **Control.** Let a nonce that has passed under `c` be tested again under `-c`, for a short shift `ν = c s₁` of length 100 or more. Put
`φ(z) = exp(-⟨ν, z - o⟩/20Δ²)`. Given that both tests pass, the mean of `φ` at the second response is at least `1 + ‖ν‖²/25Δ²` times its mean at a
response with no shift. Both tests pass with a chance of at least one half. -/
theorem second_leans {k : ℕ} (hk : Scale k) {s₁ : Vec 5 ℤ} {c : Chal} (hc : Fit c) (hν : ShortShift (scale c s₁))
    (long : 100 ^ 2 ≤ ∑ i, scale c s₁ i ^ 2) (r : Cover) (known known' : Pieces Fp) (D D' : Fp) (o : Vec 5 ℝ) :
    let φ := lean (scale (-c) s₁) o (1 / (20 * stepSize k ^ 2)); let R := secondResponse k s₁ r known known' c D D' o
    .ofReal (1 + (∑ i, scale c s₁ i ^ 2 : ℤ) / (25 * stepSize k ^ 2)) * (mean (table.bind (smoothed k o)) φ * mean R (·.elim 0 1)) ≤
      mean R (·.elim 0 φ) ∧ mean (table.bind (smoothed k o)) φ ≠ ⊤ ∧ 2⁻¹ ≤ mean (table.bind (smoothed k o)) φ ∧
      2⁻¹ ≤ mean R (·.elim 0 1) := by
  intro φ R
  obtain ⟨e0, e1⟩ := testError_mem
  obtain ⟨s0, s1⟩ := step_mem hk
  have hν' : ShortShift (scale (-c) s₁) := scale_neg' c s₁ ▸ short_neg hν
  have same : ∑ i, scale (-c) s₁ i ^ 2 = ∑ i, scale c s₁ i ^ 2 := by simp only [scale_neg', Pi.neg_apply, neg_sq]
  have p0 := half_le_passRate hk hc r known D; have p1 := half_le_passRate hk (fit_neg hc) r known' D'
  set l : ℝ := 1 / (20 * stepSize k ^ 2) with hl
  set P := passRate k r known c D * passRate k r known' (-c) D' * exp (2 * logRatio k (scale c s₁) 0) with hP
  have P0 : 0.7 ≤ P := both_ge p0.1 p1.1 (tilt_zero_ge hk hν)
  let Out (x : Vec 5 ℤ) := (logRatio k (scale c s₁) x < -farEnd k ∨ logRatio k (scale (-c) s₁) x < -farEnd k) ∨
    (level k - bits 16 < logRatio k (scale c s₁) x ∨ level k - bits 16 < logRatio k (scale (-c) s₁) x)
  have out : mean table (fun x => ind (Out x)) ≤ .ofReal (1 / 2 ^ 56) := by
    have f {ν} (h : ShortShift ν) : mean table (fun x => ind (logRatio k ν x < -farEnd k)) ≤ .ofReal (1 / 2 ^ 58) := by
      rw [mean_ind]; exact (far_le hk h).trans (ENNReal.ofReal_le_ofReal (Tests.bits_le 58 (by norm_num)))
    refine (mean_ind_or_le ..).trans ((add_le_add ((mean_ind_or_le ..).trans (add_le_add (f hν) (f hν')))
      ((mean_ind_or_le ..).trans (add_le_add (top_le hk hν) (top_le hk hν')))).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have S0 : (100 ^ 2 : ℝ) ≤ (∑ i, scale c s₁ i ^ 2 : ℤ) := by exact_mod_cast long
  have S1 : ((∑ i, scale c s₁ i ^ 2 : ℤ) : ℝ) ≤ 843 ^ 2 := by exact_mod_cast hν.1
  have both : mean R (·.elim 0 1) ≤ .ofReal (P * (1 + testError) ^ 2 + 1 / 2 ^ 59) := by
    have t := (tested_twice hk hc hν r known known' D D').1
    have e : -((∑ i, scale c s₁ i ^ 2 : ℤ) : ℝ) / (9 * stepSize k ^ 2) = 2 * logRatio k (scale c s₁) 0 := by
      simp only [logRatio, Pi.zero_apply, zero_mul, sum_const_zero, Int.cast_zero]
      field_simp
      ring
    rw [e] at t
    have b : bits 167 ≤ 1 / 2 ^ 60 := Tests.bits_le 60 (by norm_num)
    have : mean R (·.elim 0 1) = twoTests k s₁ r known known' c (-c) D D' True := by
      rw [twoTests_eq, mean_second]; simp only [Pi.one_apply, mean_const, mul_one]
    rw [this]
    have : 0 ≤ P * (1 + testError) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    exact ENNReal.le_ofReal_iff_toReal_le (PMF.apply_ne_top _ _) (by linarith) |>.2 (by linarith)
  have inner (x) (h : ¬ Out x) : .ofReal (P * (1 - testError) ^ 2) ≤ passMass k s₁ r known c D D x * passMass k s₁ r known' (-c) D' D' x := by
    simp only [Out, not_or, not_lt] at h
    have u := (((follows hk hc hν r x known D).2 h.1.1).2 h.2.1).1
    have u' := (((follows hk (fit_neg hc) hν' r x known' D').2 h.1.2).2 h.2.2).1
    rw [passMass_eq, passMass_eq, ← ENNReal.ofReal_mul (chance_nonneg ..), hP, ← logRatio_add_neg hk _ x, ← scale_neg', exp_add]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq (by ring)) (mul_le_mul u u' ?_ (chance_nonneg ..)))
    have := passRate_pos k r known' (-c) D'; have : 0 < 1 - testError := by linarith
    positivity
  have pos : 2⁻¹ ≤ mean R (·.elim 0 1) := by
    have a : ENNReal.ofReal (1 - 1 / 2 ^ 56) ≤ mean table fun x => ind (¬ Out x) := by
      rw [ENNReal.ofReal_sub _ (by norm_num), ENNReal.ofReal_one, tsub_le_iff_left, ← mean_ind_add_not table Out]
      exact add_le_add out le_rfl
    have b : .ofReal (P * (1 - testError) ^ 2) * mean table (fun x => ind (¬ Out x)) ≤ mean R (·.elim 0 1) := by
      rw [mean_second, ← mean_mul]
      refine mean_mono _ fun x _ => ?_
      simp only [Pi.one_apply, mean_const, mul_one]
      by_cases h : Out x
      · simp [ind_neg (not_not.2 h)]
      · rw [ind_pos h, mul_one]; exact inner x h
    refine le_trans ?_ ((mul_le_mul_right a _).trans b)
    have h := half_numbers P0 e0.le e1
    rw [← ENNReal.ofReal_mul h.1, show (2⁻¹ : ℝ≥0∞) = .ofReal (1 / 2) by rw [ENNReal.ofReal_div_of_pos two_pos]; simp]
    exact ENNReal.ofReal_le_ofReal h.2
  have lo := le_lean (scale (-c) s₁) o hk l
  have hi := lean_le (scale (-c) s₁) o hk l
  have hi2 := lean_le (scale (-c) s₁) o hk (2 * l)
  have split : mean table (fun x => mean (smoothed k o x) φ) ≤ mean table (fun x => ind (¬ Out x) * mean (smoothed k o x) φ) +
      ((2 ^ 29)⁻¹ * mean table (fun x => mean (smoothed k o x) (lean (scale (-c) s₁) o (2 * l))) + 2 ^ 29 * mean table fun x => ind (Out x)) := by
    rw [← mean_mul, ← mean_mul, ← mean_add, ← mean_add]
    refine mean_mono _ fun x _ => ?_
    by_cases h : Out x
    · refine le_add_left ?_
      rw [← mean_mul, ← mean_add_const]
      refine mean_mono _ fun z _ => ?_
      have := mul_ind_le (φ z) (Out x)
      rwa [ind_pos h, mul_one, lean_sq, ← ind_pos h] at this
    · rw [ind_pos h, one_mul]; exact le_self_add
  have main : .ofReal (exp (l * (∑ i, scale c s₁ i ^ 2 : ℤ))) * (.ofReal (P * (1 - testError) ^ 2) *
      mean table fun x => ind (¬ Out x) * mean (smoothed k o x) φ) ≤ mean R (·.elim 0 φ) := by
    rw [mean_second, ← mean_mul, ← mean_mul]
    refine mean_mono _ fun x _ => ?_
    simp only [φ, lean_add, same, mean_mul]
    by_cases h : Out x
    · simp [ind_neg (not_not.2 h)]
    · rw [ind_pos h, one_mul, mul_left_comm]; exact mul_le_mul_left (inner x h) _
  rw [mean_bind]
  rw [same] at hi hi2
  clear_value P
  clear inner hP p0 p1 long hν hν' same
  generalize ((∑ i, scale c s₁ i ^ 2 : ℤ) : ℝ) = S at *
  generalize (mean table fun x => ind (¬ Out x) * mean (smoothed k o x) φ) = N at *
  generalize (mean table fun x => ind (Out x)) = Q at *
  generalize (mean table fun x => mean (smoothed k o x) (lean (scale (-c) s₁) o (2 * l))) = M' at *
  generalize mean R (·.elim 0 1) = b at *
  generalize mean R (·.elim 0 φ) = A at *
  simp only [φ] at split ⊢
  generalize (mean table fun x => mean (smoothed k o x) (lean (scale (-c) s₁) o l)) = M at *
  have a : stepSize k ^ 2 ≤ 30691 ^ 2 := by gcongr
  have a' : 20460 ^ 2 ≤ stepSize k ^ 2 := by gcongr
  have u0 : 5e-7 ≤ l * S := by rw [hl, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
  have u1 : l * S ≤ 1e-4 := by rw [hl, one_div, inv_mul_eq_div, div_le_iff₀ (by positivity)]; linarith
  have b200 : bits 200 = 1 / 2 ^ 200 := by exact_mod_cast bits_nat 200
  have top : M ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) hi
  lift M to NNReal using top
  have M0 : (0.99 : ℝ) ≤ M := by
    rw [slight, b200, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by norm_num), ENNReal.one_le_ofReal] at lo
    nlinarith
  have two : M' ≤ .ofReal 2 := by
    refine hi2.trans ?_
    rw [show (2 * l) ^ 2 * (10.7 * stepSize k ^ 2) / 2 * S = 1.07 * (l * S) by rw [hl]; field_simp; ring, slight, b200,
      ← ENNReal.ofReal_mul (by norm_num)]
    have := (abs_le.1 (Real.abs_exp_sub_one_le (x := 1.07 * (l * S)) (by rw [abs_le]; constructor <;> linarith))).2
    rw [abs_of_nonneg (by linarith)] at this
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  have rest : ((2 : ℝ≥0∞) ^ 29)⁻¹ * M' + 2 ^ 29 * Q ≤ .ofReal (1 / 2 ^ 26) := by
    have t : (2 : ℝ≥0∞) ^ 29 = .ofReal (2 ^ 29) := by rw [ENNReal.ofReal_pow (by norm_num)]; simp
    refine (add_le_add (mul_le_mul_right two _) (mul_le_mul_right out _)).trans ?_
    rw [t, ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have N0 : ENNReal.ofReal (M - 1 / 2 ^ 26) ≤ N := by
    rw [ENNReal.ofReal_sub _ (by norm_num), ENNReal.ofReal_coe_nnreal]
    exact tsub_le_iff_right.2 (split.trans (add_le_add le_rfl rest))
  refine ⟨le_trans ?_ (le_trans (mul_le_mul_right (mul_le_mul_right N0 _) _) main), ENNReal.coe_ne_top, ?_, pos⟩
  · refine (mul_le_mul_right (mul_le_mul_right both _) _).trans ?_
    have : 0 ≤ 1 + S / (25 * stepSize k ^ 2) := by positivity
    rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul M.coe_nonneg, ← ENNReal.ofReal_mul this, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (exp_pos _).le, show S / (25 * stepSize k ^ 2) = 0.8 * (l * S) by rw [hl]; field_simp; ring]
    exact ENNReal.ofReal_le_ofReal (second_numbers P0 u0 e0.le e1 M0 le_rfl u1 le_rfl)
  · rw [← ENNReal.ofReal_coe_nnreal, show (2⁻¹ : ℝ≥0∞) = .ofReal (1 / 2) by rw [ENNReal.ofReal_div_of_pos two_pos]; simp]
    exact ENNReal.ofReal_le_ofReal (by linarith)

/-! ## Witnesses -/
/-- **Witness.** For each short shift that is not zero, two nonces of the table meet the premises of `other_scale` and of `no_coin`. -/
theorem range_met {k : ℕ} (hk : Scale k) {ν : Vec 5 ℤ} (hν : ShortShift ν) (h0 : ν ≠ 0) : ∃ x ∈ table.support, ∃ x' ∈ table.support,
    -farEnd k ≤ logRatio k ν x' ∧ logRatio k ν x' + 1 / 2 ^ 30 ≤ logRatio k ν x ∧ logRatio k ν x ≤ level k - bits 16 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h0
  have hi : ν i ≠ 0 := hi
  obtain ⟨s0, s1⟩ := step_mem hk
  have f := farEnd_ge hk; have l := Tests.level_mem hk; have b : bits 16 ≤ 1 / 2 ^ 16 := Tests.bits_le 16 (by norm_num)
  have t := logRatio_at_zero hk h0
  refine ⟨0, table_support.2 (by simp), Pi.single i (ν i).sign, table_support.2 fun j => ?_, ?_⟩
  · by_cases h : j = i
    · subst h; rw [Pi.single_eq_same]; rcases lt_trichotomy (ν j) 0 with h | h | h <;> simp [h, Int.sign_eq_neg_one_of_neg, Int.sign_eq_one_of_pos]
    · simp [Pi.single_eq_of_ne h]
  have d : ∑ j, (Pi.single i (ν i).sign : Vec 5 ℤ) j * ν j = |ν i| := by
    rw [sum_eq_single i (fun j _ h => by simp [Pi.single_eq_of_ne h]) (by simp), Pi.single_eq_same, Int.sign_mul_self_eq_abs]
  have a0 : (1 : ℝ) ≤ (|ν i| : ℤ) := by exact_mod_cast Int.one_le_abs hi
  have a1 : ((|ν i| : ℤ) : ℝ) ≤ 196 := by exact_mod_cast size_le_iff_abs.1 hν.2 i
  have S1 : ((∑ i, ν i ^ 2 : ℤ) : ℝ) ≤ 843 ^ 2 := by exact_mod_cast hν.1
  simp only [logRatio, d, Pi.zero_apply, zero_mul, sum_const_zero, Int.cast_zero, mul_zero, zero_add] at t ⊢
  clear d hν h0
  generalize ((∑ i, ν i ^ 2 : ℤ) : ℝ) = S at *
  generalize ((|ν i| : ℤ) : ℝ) = a at *
  generalize stepSize k = Δ at *
  have e : -(2 * Δ * a + S) / (18 * Δ ^ 2) = -S / (18 * Δ ^ 2) - a / (9 * Δ) := by field_simp; ring
  have x0 : 1 / 2 ^ 30 ≤ a / (9 * Δ) := by rw [le_div_iff₀ (by positivity)]; linarith
  have x1 : a / (9 * Δ) ≤ 0.01 := by rw [div_le_iff₀ (by positivity)]; linarith
  have x2 : -0.01 ≤ -S / (18 * Δ ^ 2) := by rw [le_div_iff₀ (by positivity)]; nlinarith
  rw [e]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **Witness.** With the key and the challenge of `near_limit`, whose shift has the length 842.8, all premises of Lemma 3 hold at the nonce zero for
all public values, and a pass has a chance between 0.85 and 0.93. -/
theorem verdict_met {k : ℕ} (hk : Scale k) (r : Cover) (known : Pieces Fp) (D : Fp) :
    let n := nonceOf r 0 alignedKey; let θ := logRatio k (scale wideChallenge alignedKey) 0
    let b := chance k (coin k) known (pieceOf known (statistic k alignedKey n wideChallenge) D) D
    n.reply = (fun i => (cross n.x alignedKey i : Short)) - ∑ U, n.known U - n.hidden ∧ θ < 0 ∧
      Follows (passRate k r known wideChallenge D) θ b ∧ 0.85 ≤ b ∧ b ≤ 0.93 := by
  intro n θ b
  obtain ⟨-, -, hc, -, hν, S⟩ := near_limit
  obtain ⟨s0, s1⟩ := step_mem hk
  obtain ⟨e0, e1⟩ := testError_mem
  have e : θ = -710447 / (18 * stepSize k ^ 2) := by
    simp only [θ, logRatio, S, Pi.zero_apply, zero_mul, sum_const_zero, Int.cast_zero, mul_zero, zero_add]; norm_num
  obtain ⟨w, f⟩ := follows hk hc hν r 0 known D
  have p0 := (half_le_passRate hk hc r known D).1
  have l := Tests.level_mem hk
  have p1 : passRate k r known wideChallenge D ≤ exp (-0.0799) := by
    have b17 : bits 17 ≤ 1 / 2 ^ 17 := Tests.bits_le 17 (by norm_num)
    exact exp_le_exp.2 (by linarith [w.1])
  have f : -farEnd k ≤ θ → θ ≤ level k - bits 16 → Follows (passRate k r known wideChallenge D) θ b := fun h => (f h).2
  refine ⟨by simp only [n, nonceOf]; abel, ?_⟩
  clear_value θ b
  clear S hν w hc
  have t0 : θ < 0 := by rw [e]; exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  have t1 : -1e-4 ≤ θ := by
    have : 20460 ^ 2 ≤ stepSize k ^ 2 := by gcongr
    rw [e, le_div_iff₀ (by positivity)]; linarith
  have b16 : bits 16 ≤ 1 / 2 ^ 16 := Tests.bits_le 16 (by norm_num)
  have f := f (by linarith [farEnd_ge hk]) (by linarith)
  generalize passRate k r known wideChallenge D = p at f p0 p1 ⊢
  have p1 : p ≤ 0.925 := by
    have h' := Real.quadratic_le_exp_of_nonneg (x := 0.0799) (by norm_num)
    have m : exp (-0.0799) * exp 0.0799 = (1 : ℝ) := by rw [← exp_add]; norm_num
    nlinarith [exp_pos (-0.0799 : ℝ)]
  have x0 := add_one_le_exp θ
  have x1 : exp θ ≤ 1 := exp_le_one_iff.2 t0.le
  refine ⟨t0, f, le_trans ?_ f.1, f.2.trans ?_⟩
  · have : 0.859 ≤ p * exp θ := by nlinarith
    nlinarith
  · have : p * exp θ ≤ 0.925 := by nlinarith
    nlinarith

end MoulinCores.Witness
