import Ml87.Glaze.JointTest.Statement.Redraw
import Ml87.Glaze.JointTest.Proof.NonceMix
import Ml87.Glaze.Common.Tools.GaussShift
import Ml87.Glaze.Common.Tools.Given
import Ml87.Glaze.Common.Tools.ChallengeSpectrum
-- A copy of `JointTest.Proof.NonceRound`, cut to what is used here, with no constant changed.
/-! # The rounding of deviation 16: a table, a coin, and the divergence from the discrete Gaussian -/
noncomputable section
namespace JointTest.Proof
open MeasureTheory Real Finset Classical Common Common.Gauss
open scoped ENNReal
variable {β : Type} {a : ℝ}

/-- The weak triangle inequality, by the inequality of Cauchy and Schwarz. -/
theorem renyi_le_sqrt (ha : 1 < a) (p q r : PMF β) (hq : ∀ x, q x ≠ 0) :
    renyi a p r ≤ renyi (2 * a) p q ^ (1 / 2 : ℝ) * renyi (2 * a - 1) q r ^ (1 / 2 : ℝ) := by
  have h := holder (fun x => p x ^ (2 * a) * q x ^ (1 - 2 * a)) (fun x => q x ^ (2 * a - 1) * r x ^ (1 - (2 * a - 1)))
    (θ := 1 / 2) (by norm_num) (by norm_num)
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← renyi_eq_sum, ← renyi_eq_sum] at h
  refine le_trans (le_of_eq ?_) h
  rw [renyi_eq_sum]
  refine tsum_congr fun x => ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_assoc, ← mul_assoc (q x ^ _),
    ← ENNReal.rpow_add _ _ (hq x) (PMF.apply_ne_top _ _), show (1 - 2 * a) * (1 / 2) + (2 * a - 1) * (1 / 2) = 0 by ring,
    ENNReal.rpow_zero, one_mul]
  congr 2 <;> ring

/-- A ratio near one, up to its mean and a small loss. -/
theorem renyi_near (p q : PMF β) {z : β → ℝ} {e l b : ℝ} (hb : 1 < b) (e0 : 0 ≤ e) (e1 : e ≤ 1 / 1000) (be : 2.01 * b * e ≤ 1)
    (l0 : 0 ≤ l) (l1 : l ≤ 1 / 4) (hz : ∀ x, |z x - 1| ≤ e)
    (h : ∀ x, p x ≤ q x * .ofReal (z x / ((mean q fun x => .ofReal (z x)).toReal - l))) :
    renyi b p q ≤ .ofReal (exp (2 * b * l + (2.01 * b * e) ^ 2)) := by
  have z0 : ∀ x, 1 - e ≤ z x ∧ z x ≤ 1 + e := fun x => ⟨by linarith [(abs_le.1 (hz x)).1], by linarith [(abs_le.1 (hz x)).2]⟩
  have up : mean q (fun x => .ofReal (z x)) ≤ .ofReal (1 + e) := mean_le _ fun x _ => ENNReal.ofReal_le_ofReal (z0 x).2
  have lo : .ofReal (1 - e) ≤ mean q fun x => .ofReal (z x) :=
    (mean_const q _).ge.trans (mean_mono _ fun x _ => ENNReal.ofReal_le_ofReal (z0 x).1)
  have fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top up
  set Z := (mean q fun x => .ofReal (z x)).toReal with hZ
  have Z0 : 1 - e ≤ Z := (ENNReal.ofReal_le_iff_le_toReal fin).1 lo
  have Z1 : Z ≤ 1 + e := ENNReal.toReal_le_of_le_ofReal (by linarith) up
  have Zp : 0 < Z := by linarith
  have one : mean q (fun x => .ofReal (z x / Z)) = 1 := by
    simp only [div_eq_inv_mul, ENNReal.ofReal_mul (inv_pos.2 Zp).le, mean_mul]
    rw [← ENNReal.ofReal_toReal fin, ← ENNReal.ofReal_mul (inv_pos.2 Zp).le, inv_mul_cancel₀ Zp.ne', ENNReal.ofReal_one]
  have pt : ∀ x, (z x / Z) ^ b + b ≤ 1 + (2.01 * b * e) ^ 2 + b * (z x / Z) := fun x => by
    have s : |z x / Z - 1| ≤ 2.01 * e := by
      rw [div_sub_one Zp.ne', abs_div, abs_of_pos Zp, div_le_iff₀ Zp, abs_le]
      constructor <;> nlinarith [z0 x]
    have t : |b * (z x / Z - 1)| ≤ 2.01 * b * e := by
      rw [abs_mul, abs_of_pos (by linarith)]; nlinarith
    have u := (abs_le.1 (abs_exp_sub_one_sub_id_le (t.trans be))).2
    have v : (z x / Z) ^ b ≤ exp (b * (z x / Z - 1)) := by
      rw [mul_comm, exp_mul]
      exact rpow_le_rpow (div_nonneg (by linarith [z0 x]) Zp.le) (by linarith [add_one_le_exp (z x / Z - 1)]) (by linarith)
    have w : (b * (z x / Z - 1)) ^ 2 ≤ (2.01 * b * e) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) t 2
    linarith
  have mom : mean q (fun x => .ofReal ((z x / Z) ^ b)) ≤ .ofReal (1 + (2.01 * b * e) ^ 2) := by
    have := mean_mono q (g := fun x => .ofReal ((z x / Z) ^ b) + .ofReal b)
      (g' := fun x => .ofReal (1 + (2.01 * b * e) ^ 2) + .ofReal b * .ofReal (z x / Z)) fun x _ => by
        have n := div_nonneg (show 0 ≤ z x by linarith [z0 x]) Zp.le
        rw [← ENNReal.ofReal_add (rpow_nonneg n _) (by linarith), ← ENNReal.ofReal_mul (by linarith),
          ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by linarith) n)]
        exact ENNReal.ofReal_le_ofReal (pt x)
    rw [mean_add, mean_add, mean_const, mean_const, mean_mul, one, mul_one] at this
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).1 this
  have k : Z / (Z - l) ≤ exp (2 * l) := le_trans (by rw [div_le_iff₀ (by linarith)]; nlinarith) (add_one_le_exp _)
  rw [renyi_eq_sum, exp_add, ENNReal.ofReal_mul (exp_pos _).le]
  refine le_trans ?_ (mul_le_mul_right (mom.trans (ENNReal.ofReal_le_ofReal (by linarith [add_one_le_exp ((2.01 * b * e) ^ 2)]))) _)
  rw [mean, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => (mul_le_mul_left (ENNReal.rpow_le_rpow (h x) (by linarith)) _).trans ?_
  have n := div_nonneg (show 0 ≤ z x by linarith [z0 x]) Zp.le
  have s : q x ^ b * q x ^ (1 - b) ≤ q x := by
    by_cases c : q x = 0
    · rw [c, ENNReal.zero_rpow_of_pos (by linarith), zero_mul]
    · rw [← ENNReal.rpow_add _ _ c (PMF.apply_ne_top _ _), add_sub_cancel, ENNReal.rpow_one]
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), mul_right_comm, mul_left_comm, ← ENNReal.ofReal_mul (exp_pos _).le,
    ENNReal.ofReal_rpow_of_nonneg (div_nonneg (by linarith [z0 x]) (by linarith)) (by linarith)]
  refine mul_le_mul' s (ENNReal.ofReal_le_ofReal ?_)
  rw [show z x / (Z - l) = Z / (Z - l) * (z x / Z) by field_simp, mul_rpow (div_nonneg Zp.le (by linarith)) n,
    show 2 * b * l = 2 * l * b by ring, exp_mul]
  exact mul_le_mul_of_nonneg_right (rpow_le_rpow (div_nonneg Zp.le (by linarith)) k (by linarith)) (rpow_nonneg n _)

theorem flip_true {p : ℝ} : flip p true = .ofReal (min p 1) := by
  haveI : IsProbabilityMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) := ⟨by simp⟩
  have m : Measurable fun w : ℝ => decide (w < p) := measurable_to_bool (by
    rw [show (fun w : ℝ => decide (w < p)) ⁻¹' {true} = Set.Iio p by ext; simp]; exact measurableSet_Iio)
  rw [flip, mix_apply _ (measurable_pure m)]
  have e : (fun w : ℝ => (pure (decide (w < p)) : PMF Bool) true) = (Set.Iio p).indicator 1 := funext fun w => by
    show PMF.pure _ _ = _
    by_cases c : w < p <;> simp [c]
  rw [e, lintegral_indicator_one measurableSet_Iio, Measure.restrict_apply measurableSet_Iio, Set.inter_comm, Set.Ico_inter_Iio,
    volume_Ico, sub_zero, min_comm]

/-- A word falls in the interval of its index. -/
theorem find_mass {N n : ℕ} [NeZero N] (m : ℕ → ℕ) (tot : ∑ i ∈ range n, m i ≤ N) {j : ℕ} (hj : j < n) :
    (Common.unif (Fin N)).map (fun x => (List.range n).find? fun j => x.val < ∑ i ∈ range (j + 1), m i) (some j) = m j / N := by
  have mono : Monotone fun k => ∑ i ∈ range k, m i := fun a b h => sum_le_sum_of_subset (range_mono h)
  have top : ∑ i ∈ range (j + 1), m i ≤ N := (mono hj).trans tot
  rw [← mean_ind_eq, mean_map, mean_unif_ind, Fintype.card_fin]
  congr 2
  rw [← add_tsub_cancel_left (∑ i ∈ range j, m i) (m j), ← sum_range_succ, ← Nat.card_Ico, ← card_map Fin.valEmbedding]
  congr 1
  ext x
  simp only [mem_map, mem_filter, mem_univ, true_and, List.find?_range_eq_some, decide_eq_true_eq, List.mem_range, hj,
    Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not, not_lt, Fin.valEmbedding_apply, mem_Ico]
  constructor
  · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
    refine ⟨?_, h1⟩
    rcases j with _ | j
    · simp
    · exact h2 j j.lt_succ_self
  · rintro ⟨h1, h2⟩
    exact ⟨⟨x, h2.trans_le top⟩, ⟨h2, fun k hk => (mono hk).trans h1⟩, rfl⟩

theorem tableMass_le (v : ℤ) : (tableMass v : ℝ) / 2 ^ 128 ≤ (gauss 16 0 v).toReal := by
  rw [div_le_iff₀ (by positivity), mul_comm, tableMass]
  split_ifs
  exacts [Nat.floor_le (by positivity), by rw [Nat.cast_zero]; positivity]

theorem table_total : ∑ i ∈ range 449, tableMass ((i : ℤ) - 224) ≤ 2 ^ 128 := by
  have a : ∑ i ∈ range 449, (tableMass ((i : ℤ) - 224) : ℝ) / 2 ^ 128 ≤ 1 := by
    refine (sum_le_sum fun i _ => tableMass_le _).trans ?_
    rw [← ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _, ← sum_image (g := fun i : ℕ => (i : ℤ) - 224) (f := gauss 16 0)
      fun _ _ _ _ e => by simpa using e]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by
      rw [ENNReal.ofReal_one, ← (gauss 16 0).tsum_coe]; exact ENNReal.sum_le_tsum _)
  rw [← sum_div, div_le_one (by positivity)] at a
  exact_mod_cast a

theorem find_shift {N n : ℕ} [NeZero N] (m : ℕ → ℕ) (tot : ∑ i ∈ range n, m i ≤ N) (o v : ℤ) :
    (Common.unif (Fin N)).map (fun x => ((List.range n).find? fun j => x.val < ∑ i ∈ range (j + 1), m i).map fun j : ℕ => (j : ℤ) - o)
      (some v) = if 0 ≤ v + o ∧ v + o < n then (m (v + o).toNat : ℝ≥0∞) / N else 0 := by
  split_ifs with h
  · rw [← find_mass m tot (j := (v + o).toNat) (by omega), ← mean_ind_eq, ← mean_ind_eq, mean_map, mean_map]
    refine mean_congr _ fun x _ => ind_congr ?_
    generalize List.find? _ _ = y
    rcases y with _ | k
    · simp
    · simp only [Option.map_some, Option.some.injEq]; omega
  · by_contra c
    obtain ⟨x, -, e⟩ := (PMF.mem_support_map_iff ..).1 c
    obtain ⟨j, e1, e2⟩ := Option.map_eq_some_iff.1 e
    have := List.mem_range.1 (List.mem_of_find?_eq_some e1)
    exact h (by omega)

theorem table_apply (v : ℤ) : (Common.unif (Fin (2 ^ 128))).map table (some v) = .ofReal (tableMass v / 2 ^ 128) := by
  have e : table = fun x : Fin (2 ^ 128) => ((List.range 449).find? fun j => x.val < ∑ i ∈ range (j + 1),
      tableMass ((i : ℤ) - 224)).map fun j : ℕ => (j : ℤ) - 224 := funext fun x => by
    unfold table; generalize List.find? _ _ = y; cases y <;> rfl
  rw [e, find_shift (fun i => tableMass (i - 224)) table_total 224 v]
  split_ifs with h
  · rw [Int.toNat_of_nonneg h.1, add_sub_cancel_right, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, Nat.cast_pow, Nat.cast_ofNat]
  · rw [tableMass, if_neg fun c => h (by have := abs_le.1 c; omega), Nat.cast_zero, zero_div, ENNReal.ofReal_zero]

/-- The value that is kept. -/
theorem kept_apply {p : PMF (Option ℤ)} {k : Option ℤ → PMF Bool} (h0 : k none true = 0)
    (pos : ∑' v, p (some v) * k (some v) true ≠ 0) (v : ℤ) :
    (given (p.bind fun o => (k o).bind fun b => PMF.pure (o, b)) fun x => x.2 = true).map (fun x => x.1.getD 0) v =
      p (some v) * k (some v) true * (∑' v, p (some v) * k (some v) true)⁻¹ := by
  set t := p.bind fun o => (k o).bind fun b => PMF.pure (o, b)
  have ta : ∀ o b, t (o, b) = p o * k o b := fun o b => by
    rw [PMF.bind_apply, tsum_eq_single o fun a' h => by simp [PMF.bind_apply, h.symm], PMF.bind_apply,
      tsum_eq_single b fun b' h => by simp [h.symm]]
    simp
  have sum : ∀ φ : Option ℤ → ℝ≥0∞, ∑' x : Option ℤ × Bool, (if x.2 = true then t x else 0) * φ x.1 =
      ∑' v, p (some v) * k (some v) true * φ (some v) := fun φ => by
    rw [ENNReal.tsum_prod', (Option.some_injective ℤ).tsum_eq (f := fun o => p o * k o true * φ o) fun o ho => by
      rcases o with _ | v
      · simp [h0] at ho
      · exact ⟨v, rfl⟩]
    exact tsum_congr fun o => by simp [tsum_bool, ta]
  have ev : t.toOuterMeasure {x | x.2 = true} = ∑' v, p (some v) * k (some v) true := by
    have := sum 1
    simp only [Pi.one_apply, mul_one] at this
    rw [PMF.toOuterMeasure_apply, ← this]
    exact tsum_congr fun x => Set.indicator_apply _ _ _
  rw [← mean_ind_eq, mean_map, mean]
  simp only [given_apply (ev ▸ pos), ev, mul_right_comm _ (_ : ℝ≥0∞)⁻¹, ENNReal.tsum_mul_right]
  refine congrArg (· * _) (Eq.trans (tsum_congr fun x => by congr) ((sum fun o => ind (o.getD 0 = v)).trans ?_))
  rw [tsum_eq_single v fun w hw => by simp [ind, hw]]
  simp [ind]

theorem theta_near {s : ℝ} (hs : 3 ≤ s) (u : ℝ) : 0.999 * (s * √(2 * π)) ≤ theta s u ∧ theta s u ≤ 1.001 * (s * √(2 * π)) := by
  have d : delta 3 ≤ 0.001 := delta_three_le.trans ((rpow_le_rpow_of_exponent_le one_le_two
    (show (-255.2 : ℝ) ≤ -(10 : ℕ) by norm_num)).trans (by rw [rpow_neg zero_le_two, rpow_natCast]; norm_num))
  have t := theta_mem (a := 3) (by norm_num) hs u
  have p : 0 ≤ s * √(2 * π) := by positivity
  constructor <;> nlinarith [t.1, t.2]

theorem gauss_tail {f : ℝ} (hf : |f| ≤ 1 / 2) : mean (gauss 16 f) (fun v => ind (¬ |v| ≤ 224)) ≤ .ofReal (2⁻¹ ^ 135) := by
  rw [← mul_one (ENNReal.ofReal _), ← (gauss 160 f).tsum_coe, ← ENNReal.tsum_mul_left, mean]
  refine ENNReal.tsum_le_tsum fun v => ?_
  by_cases h : |v| ≤ 224
  · simp [ind, h]
  rw [ind, if_pos h, mul_one, gauss_apply (by norm_num), gauss_apply (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have a := (theta_near (s := 16) (by norm_num) f).1
  have b := (theta_near (s := 160) (by norm_num) f).2
  have r : 0 < √(2 * π) := by positivity
  have t : 224.5 ≤ |(v : ℝ) - f| := by
    have : (225 : ℝ) ≤ |(v : ℝ)| := by exact_mod_cast (show (225 : ℤ) ≤ |v| by omega)
    linarith [abs_sub_abs_le_abs_sub (v : ℝ) f]
  have t2 : 224.5 ^ 2 ≤ ((v : ℝ) - f) ^ 2 := by rw [← sq_abs ((v : ℝ) - f)]; exact pow_le_pow_left₀ (by norm_num) t 2
  have e : rho 16 (v - f) ≤ 2⁻¹ ^ 139 * rho 160 (v - f) := by
    rw [rho, rho, ← exp_log (show (0 : ℝ) < 2⁻¹ ^ 139 by positivity), ← exp_add, log_pow, log_inv]
    refine exp_le_exp.2 ?_
    have := log_two_lt_d9
    push_cast; linarith
  have rp := rho_pos 160 ((v : ℝ) - f)
  rw [← mul_div_assoc, div_le_div_iff₀ (theta_pos (by norm_num) _) (theta_pos (by norm_num) _)]
  calc _ ≤ 2⁻¹ ^ 139 * rho 160 (v - f) * (1.001 * (160 * √(2 * π))) :=
        mul_le_mul e b (theta_pos (by norm_num) _).le (by positivity)
    _ ≤ 2⁻¹ ^ 135 * rho 160 (v - f) * (0.999 * (16 * √(2 * π))) := by
        rw [show (139 : ℕ) = 135 + 4 from rfl, pow_add]; nlinarith [mul_pos (mul_pos (pow_pos (show (0 : ℝ) < 2⁻¹ by norm_num) 135) rp) r]
    _ ≤ _ := mul_le_mul_of_nonneg_left a (by positivity)

/-- The kept value, against the discrete Gaussian around the fraction `f` of the centre. -/
theorem renyi_kept {f : ℝ} (hf : |f| ≤ 1 / 2) {keep : ℤ → ℝ}
    (hk : ∀ v : ℤ, |v| ≤ 224 → |keep v / exp ((2 * v * f - f ^ 2 - 224) / 512) - 1| ≤ 2⁻¹ ^ 62) :
    renyi 32768 ((given (do let v ← table <$> Common.unif _; pure (v, ← flip (v.elim 0 keep))) fun x => x.2).map fun x => x.1.getD 0)
      (gauss 16 f) ≤ .ofReal (exp (2⁻¹ ^ 91)) := by
  set ex : ℤ → ℝ := fun v => exp ((2 * v * f - f ^ 2 - 224) / 512)
  set z : ℤ → ℝ := fun v => if |v| ≤ 224 then min (keep v) 1 / ex v else 1
  have ex1 : ∀ v : ℤ, |v| ≤ 224 → ex v ≤ 1 := fun v h => exp_le_one_iff.2 (by
    have : |(v : ℝ)| ≤ 224 := by exact_mod_cast h
    have : (v : ℝ) * f ≤ 224 * (1 / 2) := (le_abs_self _).trans (by rw [abs_mul]; gcongr)
    nlinarith [sq_nonneg f])
  have hz : ∀ v, |z v - 1| ≤ 2⁻¹ ^ 62 := fun v => by
    simp only [z]
    split_ifs with h
    · have p : 0 < ex v := exp_pos _
      have k := abs_le.1 (hk v h)
      have u : min (keep v) 1 / ex v ≤ keep v / ex v := by gcongr; exact min_le_left _ _
      refine abs_le.2 ⟨?_, by linarith [k.2]⟩
      rcases min_choice (keep v) 1 with e | e <;> rw [e]
      · exact k.1
      · linarith [(one_le_div p).2 (ex1 v h), show (0 : ℝ) ≤ 2⁻¹ ^ 62 by positivity]
    · simp
  have z0 : ∀ v, 0 ≤ z v ∧ z v ≤ 2 := fun v => by
    have := abs_le.1 (hz v); have : (2⁻¹ : ℝ) ^ 62 ≤ 1 := by norm_num
    constructor <;> linarith
  have t0 := theta_pos (s := 16) (by norm_num) 0
  have tf := theta_pos (s := 16) (by norm_num) f
  set C := exp (-224 / 512) * theta 16 f / theta 16 0
  have C0 : 0.5 ≤ C := by
    have a := (theta_near (s := 16) (by norm_num) f).1
    have b := (theta_near (s := 16) (by norm_num) 0).2
    have c := add_one_le_exp (-224 / 512)
    have r : 0 < √(2 * π) := by positivity
    rw [le_div_iff₀ t0]; nlinarith
  have id : ∀ v : ℤ, (gauss 16 0 v).toReal * ex v = C * (gauss 16 f v).toReal := fun v => by
    have : rho 16 (v - 0) * ex v = exp (-224 / 512) * rho 16 (v - f) := by
      rw [rho, rho, ← exp_add, ← exp_add]; congr 1; ring
    rw [gauss_apply_real (by norm_num), gauss_apply_real (by norm_num), div_mul_eq_mul_div, this]
    simp only [C]; field_simp
  set w : ℤ → ℝ := fun v => tableMass v / 2 ^ 128 * min (keep v) 1
  have wz : ∀ v, w v = tableMass v / 2 ^ 128 * ex v * z v := fun v => by
    simp only [w, z]
    split_ifs with h
    · rw [mul_assoc, mul_div_cancel₀ _ (exp_pos _).ne']
    · simp [tableMass, h]
  have w0 : ∀ v, 0 ≤ w v := fun v => by rw [wz]; have := (z0 v).1; positivity
  have mass : ∀ v, (Common.unif (Fin (2 ^ 128))).map table (some v) * flip (keep v) true = .ofReal (w v) := fun v => by
    rw [table_apply, flip_true, ← ENNReal.ofReal_mul (by positivity)]
  have up : ∀ v, w v ≤ C * ((gauss 16 f v).toReal * z v) := fun v => by
    rw [wz, ← mul_assoc, ← id]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (tableMass_le v) (exp_pos _).le) (z0 v).1
  have lo : ∀ v, ENNReal.ofReal C * (gauss 16 f v * .ofReal (z v)) ≤ .ofReal (w v) + (.ofReal C * (gauss 16 f v * ind (¬ |v| ≤ 224)) +
      if v ∈ Icc (-224 : ℤ) 224 then .ofReal (2⁻¹ ^ 127) else 0) := fun v => by
    by_cases h : |v| ≤ 224
    · rw [if_pos (mem_Icc.2 (abs_le.1 h)), ← ENNReal.ofReal_toReal (PMF.apply_ne_top (gauss 16 f) v),
        ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (by linarith)]
      refine le_trans ?_ (add_le_add_right le_add_self _)
      rw [← ENNReal.ofReal_add (w0 v) (by positivity), ← mul_assoc, ← id, wz]
      refine ENNReal.ofReal_le_ofReal ?_
      have fl : (gauss 16 0 v).toReal ≤ tableMass v / 2 ^ 128 + 2⁻¹ ^ 128 := by
        rw [tableMass, if_pos h, inv_pow, ← one_div, ← add_div, le_div_iff₀ (by positivity), mul_comm]
        exact (Nat.lt_floor_add_one _).le
      have ez : ex v * z v ≤ 2 := (mul_le_of_le_one_left (z0 v).1 (ex1 v h)).trans (z0 v).2
      have := mul_le_mul_of_nonneg_right fl (mul_nonneg (exp_pos ((2 * v * f - f ^ 2 - 224) / 512)).le (z0 v).1)
      rw [show (128 : ℕ) = 127 + 1 from rfl, pow_succ (2⁻¹ : ℝ)] at this
      rw [mul_assoc, mul_assoc]
      nlinarith [pow_pos (show (0 : ℝ) < 2⁻¹ by norm_num) 127]
    · simp only [z, if_neg h, ind, if_pos h, ENNReal.ofReal_one]
      exact le_add_left le_self_add
  have fin : mean (gauss 16 f) (fun v => .ofReal (z v)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (mean_le _ fun v _ => ENNReal.ofReal_le_ofReal (z0 v).2)
  set Z := (mean (gauss 16 f) fun v => .ofReal (z v)).toReal with hZ
  have Z0 : 0.5 ≤ Z := (ENNReal.ofReal_le_iff_le_toReal fin).1 ((mean_const _ _).ge.trans (mean_mono _ fun v _ =>
    ENNReal.ofReal_le_ofReal (by linarith [(abs_le.1 (hz v)).1, show (2⁻¹ : ℝ) ^ 62 ≤ 0.5 by norm_num])))
  have small : (2⁻¹ : ℝ) ^ 110 ≤ 1 / 4 := by norm_num
  have total : ENNReal.ofReal (C * (Z - 2⁻¹ ^ 110)) ≤ ∑' v, .ofReal (w v) := by
    have s := ENNReal.tsum_le_tsum lo
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, ENNReal.tsum_add, ENNReal.tsum_mul_left,
      tsum_eq_sum (s := Icc (-224 : ℤ) 224) fun v hv => if_neg hv, sum_congr rfl fun v hv => if_pos hv, sum_const, Int.card_Icc,
      nsmul_eq_mul, ← mean, ← mean, ← ENNReal.ofReal_toReal fin, ← ENNReal.ofReal_mul (by linarith)] at s
    replace s := s.trans (add_le_add_right (add_le_add_left (mul_le_mul_right (gauss_tail hf) _) _) _)
    rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (by positivity)] at s
    refine (ENNReal.ofReal_le_ofReal ?_).trans ((ENNReal.ofReal_sub _ (by positivity)).trans_le (tsub_le_iff_right.2 s))
    have : (((224 + 1 - -224 : ℤ).toNat : ℕ) : ℝ) * 2⁻¹ ^ 127 ≤ 0.5 * (2⁻¹ ^ 110 - 2⁻¹ ^ 135) := by
      rw [show (224 + 1 - -224 : ℤ).toNat = 449 from rfl]; norm_num
    nlinarith [show (0 : ℝ) ≤ 2⁻¹ ^ 110 - 2⁻¹ ^ 135 by norm_num]
  have pos : 0 < C * (Z - 2⁻¹ ^ 110) := mul_pos (by linarith) (by linarith)
  refine (renyi_near _ _ (l := 2⁻¹ ^ 110) (by norm_num) (by positivity) (by norm_num) (by norm_num) (by positivity) small hz
    fun v => ?_).trans (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (by norm_num)))
  have k := kept_apply (p := (Common.unif (Fin (2 ^ 128))).map table) (k := fun o => flip (o.elim 0 keep))
    (by simp [flip_true]) (by simp only [Option.elim, mass]; exact ((ENNReal.ofReal_pos.2 pos).trans_le total).ne') v
  simp only [Option.elim, mass] at k
  refine k.trans_le ((mul_le_mul' (ENNReal.ofReal_le_ofReal (up v)) (ENNReal.inv_le_inv.2 total)).trans_eq ?_)
  rw [← ENNReal.ofReal_inv_of_pos pos, ← ENNReal.ofReal_mul (mul_nonneg (by linarith) (mul_nonneg ENNReal.toReal_nonneg (z0 v).1)),
    ← ENNReal.ofReal_toReal (PMF.apply_ne_top (gauss 16 f) v), ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  congr 1
  rw [← hZ, mul_inv, mul_mul_mul_comm, mul_inv_cancel₀ (by linarith), one_mul, mul_assoc, div_eq_mul_inv]

/-- One coefficient, against the discrete Gaussian around another centre. -/
theorem renyi_rounded {c : ℝ} {keep : ℤ → ℝ} (hk : Keeps c keep) (c' : ℝ) :
    renyi 16384 (rounded c keep) (gauss 16 c') ≤ .ofReal (exp (2⁻¹ ^ 91 + 16383 * (32767 / 512 * (c - c') ^ 2))) := by
  set n := ⌊c + 1 / 2⌋
  have hf : |c - n| ≤ 1 / 2 := abs_le.2 ⟨by linarith [Int.floor_le (c + 1 / 2)], by linarith [Int.lt_floor_add_one (c + 1 / 2)]⟩
  have a := renyi_kept hf (keep := keep) fun v hv => (hk v hv).trans ((rpow_le_rpow_of_exponent_le one_le_two
    (show (-62.7 : ℝ) ≤ -(62 : ℕ) by norm_num)).trans_eq (by rw [rpow_neg zero_le_two, rpow_natCast, inv_pow]))
  have b := renyi_gauss_le (α := 3) (s := 16) (a := 32767) (by norm_num) (by norm_num) (by norm_num) (c - n) (c' - n)
  have e1 : gauss 16 c' = (gauss 16 (c' - n)).map (· + n) := by rw [gauss_map_add (by norm_num), sub_add_cancel]
  have e2 : rounded c keep = ((given (do let v ← table <$> Common.unif _; pure (v, ← flip (v.elim 0 keep))) fun x => x.2).map
      fun x => x.1.getD 0).map (· + n) := by
    rw [PMF.map_comp, rounded]; exact congrArg (PMF.map · _) (funext fun x => add_comm _ _)
  rw [e1, e2]
  refine (renyi_map (by norm_num) _ _ _).trans ((renyi_le_sqrt (by norm_num) _ (gauss 16 (c - n)) _ fun x => by
    rw [gauss_apply (by norm_num)]
    exact (ENNReal.ofReal_pos.2 (div_pos (rho_pos _ _) (theta_pos (by norm_num) _))).ne').trans ?_)
  rw [show (2 * 16384 : ℝ) = 32768 by norm_num, show (32768 - 1 : ℝ) = 32767 by norm_num]
  refine (mul_le_mul' (ENNReal.rpow_le_rpow a (by norm_num)) (ENNReal.rpow_le_rpow b (by norm_num))).trans ?_
  have d0 := delta_nonneg 3
  have d1 : delta 3 ≤ 2⁻¹ ^ 255 := delta_three_le.trans ((rpow_le_rpow_of_exponent_le one_le_two
    (show (-255.2 : ℝ) ≤ -(255 : ℕ) by norm_num)).trans_eq (by rw [rpow_neg zero_le_two, rpow_natCast, inv_pow]))
  have d2 : (2⁻¹ : ℝ) ^ 255 ≤ 2⁻¹ ^ 110 := by norm_num
  have d3 : (2⁻¹ : ℝ) ^ 110 ≤ 1 / 4 := by norm_num
  have k : (1 + delta 3) / (1 - delta 3) ≤ exp (3 * 2⁻¹ ^ 110) :=
    le_trans (by rw [div_le_iff₀ (by linarith)]; nlinarith) (add_one_le_exp _)
  have k0 : 0 ≤ (1 + delta 3) / (1 - delta 3) := div_nonneg (by linarith) (by linarith)
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.ofReal_mul (exp_pos _).le,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ((rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (rpow_le_rpow k0 k (by norm_num)) (exp_pos _).le) (exp_pos _).le) (by norm_num)).trans ?_)
  rw [← exp_mul, ← exp_add, ← exp_add, ← exp_mul]
  refine exp_le_exp.2 ?_
  have : 3 * (2⁻¹ : ℝ) ^ 110 * 32767 ≤ 2⁻¹ ^ 91 := by norm_num
  rw [sub_sub_sub_cancel_right]
  linarith

end JointTest.Proof
