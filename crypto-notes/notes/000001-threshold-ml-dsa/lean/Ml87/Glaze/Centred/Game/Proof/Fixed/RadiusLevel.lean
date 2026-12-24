import Ml87.Glaze.Centred.Game.Proof.Fixed.Plan
import Ml87.Glaze.Centred.Game.Proof.Figures.Tables
-- A copy of `Glaze.Centred.Game.Proof.Fixed.RadiusLevel` at the constants of ML-DSA-87.
/-! # The level of a radius in its shell, and the slope of the level -/
noncomputable section
namespace Glaze.Game.Fixed.Radius
open MeasureTheory ProbabilityTheory Real Prem
open Pingo.Scores (tail)
open Pingo.Scores.Proof (tail_lt tail_sub tail_anti tail_zero exists_radius chiTotal chiTotal_pos chi_Ioc chiTotal_eq
  continuous_chiDensity odds odds_pos root_mem expLo expHi expLo_le le_expHi)
open scoped ENNReal
variable {s : ℕ}

def gap (s : ℕ) : ℝ := levelAt (s + 1) - levelAt s
/-- The level of a radius: 0 at the lower end of the shell and 1 at the upper end. -/
def level (s : ℕ) (r : ℝ) : ℝ := (1 - tail 257 r - levelAt s) / gap s
/-- The radius at a level. -/
def atLevel (s : ℕ) (v : ℝ) : ℝ := sInf {r | levelAt s + v * (levelAt (s + 1) - levelAt s) ≤ (chiLaw 257).real (Set.Iic r)}

theorem level_mono (h : s < 63) : Monotone (level s) := fun _ _ l =>
  div_le_div_of_nonneg_right (by linarith [tail_anti (n := 257) (by norm_num) l]) (levelAt_pos h).le
theorem level_lt (h : s < 63) {x y : ℝ} (x0 : 0 ≤ x) (l : x < y) : level s x < level s y :=
  div_lt_div_of_pos_right (by linarith [tail_lt (n := 257) (by norm_num) x0 l]) (levelAt_pos h)
theorem le_of_level (h : s < 63) {x y : ℝ} (y0 : 0 ≤ y) (l : level s x ≤ level s y) : x ≤ y :=
  not_lt.1 fun c => (level_lt h y0 c).not_ge l
theorem level_low (s : ℕ) : level s (endAt s) = 0 := by rw [level, (end_spec s).2]; simp
theorem level_high (h : s < 63) : level s (endAt (s + 1)) = 1 := by
  rw [level, (end_spec _).2, sub_sub_cancel]; exact div_self (levelAt_pos h).ne'

theorem atLevel_spec (h : s < 63) {v : ℝ} (v0 : 0 ≤ v) (v1 : v ≤ 1) : 0 ≤ atLevel s v ∧ level s (atLevel s v) = v := by
  have g := levelAt_pos h
  have l0 := (levelAt_mem s).1
  have l1 := (levelAt_mem (s + 1)).2
  have p := mul_nonneg v0 g.le
  have q := mul_le_of_le_one_left g.le v1
  obtain ⟨r, r0, e⟩ := exists_radius (n := 257) (by norm_num) (t := 1 - (levelAt s + v * (levelAt (s + 1) - levelAt s)))
    (by linarith) (by linarith)
  have : atLevel s v = r := IsLeast.csInf_eq ⟨by rw [Set.mem_ofPred_eq, chi_Iic, e]; linarith, fun x hx => not_lt.1 fun c => by
    rw [Set.mem_ofPred_eq, chi_Iic] at hx
    rcases le_total 0 x with x0 | x0
    · linarith [tail_lt (n := 257) (by norm_num) x0 c]
    · linarith [tail_anti (n := 257) (by norm_num) x0, tail_zero (n := 257) (by norm_num)]⟩
  rw [this, level, e, gap, div_eq_iff g.ne']
  exact ⟨r0, by ring⟩

theorem within_le (h : s < 63) (t : Set ℝ) :
    within s t = (ENNReal.ofReal (gap s))⁻¹ * chiLaw 257 (Set.Ico (endAt s) (endAt (s + 1)) ∩ t) := by
  rw [within, cond_apply measurableSet_Ico, chi_shell h, gap]

theorem within_Ico (h : s < 63) {x y : ℝ} (a : endAt s ≤ x) (l : x ≤ y) (b : y ≤ endAt (s + 1)) :
    within s (Set.Ico x y) = .ofReal (level s y - level s x) := by
  have := chi_nullSingleton 257
  have g : 0 < gap s := levelAt_pos h
  rw [within_le h, Set.inter_eq_right.2 (Set.Ico_subset_Ico a b), measure_congr Ico_ae_eq_Ioc, ← ofReal_measureReal,
    ← tail_sub (by norm_num) l, ← ENNReal.ofReal_inv_of_pos g, ← ENNReal.ofReal_mul (inv_pos.2 g).le,
    level, level, ← sub_div, div_eq_inv_mul]
  congr 2; ring

theorem ends_mem (h : s ≤ 63) : 9.497 ≤ endAt s ∧ endAt s ≤ 23.597 ∧ (31 ≤ s → 17.3 ≤ endAt s) := by
  obtain ⟨a, b, c⟩ := (show ∀ s ≤ 63, 9725 ≤ Qty.below s ∧ Qty.below s ≤ 24162 ∧ (31 ≤ s → 17761 ≤ Qty.below s) by decide +kernel) s h
  obtain ⟨p, q⟩ := Qty.endAt_mem h
  have a : (9725 : ℝ) ≤ Qty.below s := by exact_mod_cast a
  have b : (Qty.below s : ℝ) ≤ 24162 := by exact_mod_cast b
  refine ⟨by linarith, by linarith, fun l => ?_⟩
  have c : (17761 : ℝ) ≤ Qty.below s := by exact_mod_cast c l
  linarith
theorem ends_far (h : s < 63) : endAt s + 2⁻¹ ^ 10 ≤ endAt (s + 1) := by
  have a : (Qty.below s : ℝ) + 2 ≤ Qty.below (s + 1) := by
    exact_mod_cast (show ∀ s < 63, Qty.below s + 2 ≤ Qty.below (s + 1) by decide +kernel) s h
  linarith [(Qty.endAt_mem h.le).2, (Qty.endAt_mem (s := s + 1) h).1]
theorem gap_mem (h : s < 63) : 1 / 1025 ≤ gap s ∧ gap s ≤ 1 / 32 ∧ (s < 31 → 1 / 33 ≤ gap s) := by
  rw [gap, levelAt_step h]
  split_ifs <;> norm_num <;> omega

theorem exp_neg_le (k : ℕ) : exp (-k) ≤ 0.368 ^ k := by
  rw [exp_neg, ← exp_one_pow, ← inv_pow]
  exact pow_le_pow_left₀ (by positivity) (inv_le_of_inv_le₀ (by norm_num) (le_trans (by norm_num) exp_one_gt_d9.le)) _

set_option exponentiation.threshold 300 in
/-- Few radii of a shell lie outside `[12, 21]`. -/
theorem outside (h : s < 63) : within s (Set.Icc 12 21)ᶜ ≤ .ofReal (2⁻¹ ^ 20) := by
  have lo : chiLaw 257 (Set.Iio 12) ≤ .ofReal (2⁻¹ ^ 20 / 50) :=
    (chi_tail 256 (a := 4 / 3) (c := -(56 : ℕ)) (by norm_num) measurableSet_Iio fun r hr r0 => by
      have : r < 12 := hr
      push_cast; nlinarith).trans (ENNReal.ofReal_le_ofReal (by
        rw [neg_neg]; exact (mul_le_mul_of_nonneg_right (exp_nat_le 56) (by positivity)).trans (by norm_num)))
  have hi : chiLaw 257 (Set.Ioi 21) ≤ .ofReal (2⁻¹ ^ 20 / 1025) :=
    (chi_tail 256 (a := 3 / 4) (c := (96 : ℕ)) (by norm_num) measurableSet_Ioi fun r hr r0 => by
      have : 21 < r := hr
      push_cast; nlinarith).trans (ENNReal.ofReal_le_ofReal
        ((mul_le_mul_of_nonneg_right (exp_neg_le 96) (by positivity)).trans (by norm_num)))
  obtain ⟨g1, -, g2⟩ := gap_mem h
  have g0 : 0 < gap s := levelAt_pos h
  rw [within_le h, ← ENNReal.ofReal_inv_of_pos g0]
  rcases lt_or_ge s 31 with c | c
  · refine (mul_le_mul_right ((measure_mono (t := Set.Iio 12 ∪ Set.Ioi 21) fun r hr => ?_).trans
      ((measure_union_le _ _).trans (add_le_add lo hi))) _).trans ?_
    · simpa [Set.mem_Icc, -not_and, not_and_or] using hr.2
    · rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal ((inv_mul_le_iff₀ g0).2 (by linarith [g2 c]))
  · refine (mul_le_mul_right ((measure_mono (t := Set.Ioi 21) fun r hr => not_le.1 fun l =>
      hr.2 ⟨by linarith [hr.1.1, (ends_mem h.le).2.2 c], l⟩).trans hi) _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal ((inv_mul_le_iff₀ g0).2 (by linarith))

/-! ## The density -/
theorem density_pos {x : ℝ} (h : 0 < x) : 0 < chiDensity 257 x := mul_pos (pow_pos h _) (exp_pos _)

theorem density_le {x y c : ℝ} (x0 : 0 < x) (y0 : 0 < y) (h : (y - x) * (256 / x - (x + y) / 2) ≤ c) :
    chiDensity 257 y ≤ exp c * chiDensity 257 x := by
  have a : (y / x) ^ 256 ≤ exp (y / x - 1) ^ 256 := pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (y / x - 1)]) _
  rw [← exp_nat_mul] at a
  rw [chiDensity, chiDensity, show y ^ (257 - 1) = x ^ 256 * (y / x) ^ 256 by rw [← mul_pow, mul_div_cancel₀ _ x0.ne'], mul_assoc,
    mul_left_comm (exp c)]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right a (exp_pos _).le).trans ?_) (by positivity)
  rw [← exp_add, ← exp_add]
  refine exp_le_exp.2 (le_trans (le_of_eq ?_) (add_le_add_left h _))
  push_cast; field_simp; ring

theorem density_up {x y : ℝ} (x0 : 0 < x) (l : x ≤ y) (h : y ≤ 16) : chiDensity 257 x ≤ chiDensity 257 y := by
  have y0 := x0.trans_le l
  simpa using density_le (c := 0) y0 x0 (mul_nonpos_of_nonpos_of_nonneg (by linarith)
    (by rw [sub_nonneg, le_div_iff₀ y0]; nlinarith))
theorem density_down {x y : ℝ} (h : 16 ≤ x) (l : x ≤ y) : chiDensity 257 y ≤ chiDensity 257 x := by
  have x0 : 0 < x := by linarith
  simpa using density_le (c := 0) x0 (x0.trans_le l) (mul_nonpos_of_nonneg_of_nonpos (by linarith)
    (by rw [sub_nonpos, div_le_iff₀ x0]; nlinarith))

theorem le_density {r t : ℚ} (r0 : 0 ≤ r) (r1 : r ≤ 64) (t0 : 0 ≤ t)
    (c : t * odds 128 * 1.2533143 * expHi (r ^ 2 / 2) ≤ r ^ 256) : t * chiTotal 257 ≤ chiDensity 257 r := by
  have o : (0 : ℝ) < odds 128 := Rat.cast_pos.2 (odds_pos _)
  have t0' : (0 : ℝ) ≤ t := Rat.cast_nonneg.2 t0
  have c' := (Rat.cast_le (K := ℝ)).2 c
  have e := le_expHi (x := r ^ 2 / 2) (by positivity) (by nlinarith)
  simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofScientific] at c' e
  rw [chiDensity, chiTotal_eq, neg_div, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), ← mul_assoc]
  refine le_trans ?_ c'
  gcongr; exact root_mem.2
theorem density_le_of {r t : ℚ} (t0 : 0 ≤ t) (c : r ^ 256 ≤ t * odds 128 * 1.253314 * expLo (r ^ 2 / 2)) :
    chiDensity 257 r ≤ t * chiTotal 257 := by
  have o : (0 : ℝ) < odds 128 := Rat.cast_pos.2 (odds_pos _)
  have t0' : (0 : ℝ) ≤ t := Rat.cast_nonneg.2 t0
  have c' := (Rat.cast_le (K := ℝ)).2 c
  have e := expLo_le (x := r ^ 2 / 2) (by positivity)
  simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_ofNat, Rat.cast_ofScientific] at c' e
  rw [chiDensity, chiTotal_eq, neg_div, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), ← mul_assoc]
  refine c'.trans ((mul_le_mul_of_nonneg_left e (by positivity)).trans ?_)
  gcongr; exact root_mem.1

theorem density_mem {z : ℝ} (a : 9.49 ≤ z) (b : z ≤ 23.6) : 0.7 * 2⁻¹ ^ 74 * chiTotal 257 ≤ chiDensity 257 z ∧
    (11.99 ≤ z → z ≤ 21.01 → 2⁻¹ ^ 40 * chiTotal 257 ≤ chiDensity 257 z) ∧ chiDensity 257 z ≤ chiTotal 257 ∧
    (17.3 ≤ z → chiDensity 257 z ≤ 1 / 8 * chiTotal 257) := by
  have n1 := le_density (r := 9.49) (t := 0.7 * 2⁻¹ ^ 74) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have n2 := le_density (r := 23.6) (t := 0.7 * 2⁻¹ ^ 74) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have n3 := le_density (r := 11.99) (t := 2⁻¹ ^ 40) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have n4 := le_density (r := 21.01) (t := 2⁻¹ ^ 40) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have n5 := density_le_of (r := 16) (t := 1) (by norm_num) (by decide +kernel)
  have n6 := density_le_of (r := 17.3) (t := 1 / 8) (by norm_num) (by decide +kernel)
  simp only [Rat.cast_mul, Rat.cast_pow, Rat.cast_div, Rat.cast_inv, Rat.cast_ofNat, Rat.cast_ofScientific, Rat.cast_one,
    one_mul] at n1 n2 n3 n4 n5 n6
  refine ⟨?_, fun c d => ?_, ?_, fun c => (density_down (by norm_num) c).trans n6⟩ <;> rcases le_total z 16 with l | l
  exacts [n1.trans (density_up (by norm_num) a l), n2.trans (density_down l b), n3.trans (density_up (by norm_num) c l),
    n4.trans (density_down l d), (density_up (by linarith) l le_rfl).trans n5, (density_down le_rfl l).trans n5]

theorem density_near {x y l u c : ℝ} (l0 : 0 < l) (hx : l ≤ x) (hy : l ≤ y) (d : |y - x| ≤ 0.000977) (c1 : 256 / l - l ≤ c)
    (c2 : ∀ z, z = x ∨ z = y → z ≤ u) (c3 : u - 256 / u ≤ c) :
    chiDensity 257 y ≤ exp (0.000977 * c) * chiDensity 257 x := by
  have x0 := l0.trans_le hx
  have p : 256 / x ≤ 256 / l := by gcongr
  have q : 256 / u ≤ 256 / x := by gcongr; exact c2 x (.inl rfl)
  refine density_le x0 (l0.trans_le hy) ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact mul_le_mul d (abs_le.2 ⟨by linarith [c2 x (.inl rfl), c2 y (.inr rfl)], by linarith⟩) (abs_nonneg _) (by norm_num)

theorem exp_small {x y : ℝ} (x0 : 0 ≤ x) (x1 : x < 1) (h : 1 ≤ y * (1 - x)) : exp x ≤ y :=
  (exp_bound_div_one_sub_of_interval x0 x1).trans ((div_le_iff₀ (by linarith)).2 h)

/-- On a short interval the level has a slope between two close bounds. -/
theorem slope (h : s < 63) {p q : ℝ} (a : 9.49 ≤ p) (l : p ≤ q) (b : q ≤ 23.6) (d : q - p ≤ 0.000977) (e : endAt s ≤ q) :
    ∃ m M, 0.7 * 2⁻¹ ^ 69 ≤ m ∧ m ≤ 129 ∧ M ≤ 1.02 * m ∧ (11.99 ≤ p → q ≤ 21.01 → 2⁻¹ ^ 35 ≤ m ∧ M ≤ 1.0093 * m) ∧
      ∀ x y, p ≤ x → x ≤ y → y ≤ q → m * (y - x) ≤ level s y - level s x ∧ level s y - level s x ≤ M * (y - x) := by
  obtain ⟨z, hz, least⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 l) (continuous_chiDensity 257).continuousOn
  obtain ⟨w, hw, most⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.2 l) (continuous_chiDensity 257).continuousOn
  obtain ⟨g1, g2, g3⟩ := gap_mem h
  have g0 : 0 < gap s := levelAt_pos h
  have T := chiTotal_pos (n := 257) (by norm_num)
  have D := density_pos (x := z) (by linarith [hz.1])
  obtain ⟨z1, z2, -⟩ := density_mem (a.trans hz.1) (hz.2.trans b)
  obtain ⟨-, -, q1, q2⟩ := density_mem (a.trans l) b
  have zq : chiDensity 257 z ≤ chiDensity 257 q := least (Set.right_mem_Icc.2 l)
  have near : |w - z| ≤ 0.000977 := abs_le.2 ⟨by linarith [hw.1, hz.2], by linarith [hw.2, hz.1]⟩
  have low {t : ℝ} (t0 : 0 ≤ t) (c : t * chiTotal 257 ≤ chiDensity 257 z) : 32 * t ≤ chiDensity 257 z / (chiTotal 257 * gap s) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left g2 (mul_nonneg t0 T.le)]
  have ratio {l u c k : ℝ} (l0 : 0 < l) (lp : l ≤ p) (qu : q ≤ u) (c1 : 256 / l - l ≤ c) (c3 : u - 256 / u ≤ c)
      (hk : exp (0.000977 * c) ≤ k) : chiDensity 257 w / (chiTotal 257 * gap s) ≤ k * (chiDensity 257 z / (chiTotal 257 * gap s)) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((density_near l0 (lp.trans hz.1) (lp.trans hw.1) near c1
      (by rintro _ (rfl | rfl); exacts [hz.2.trans qu, hw.2.trans qu]) c3).trans (mul_le_mul_of_nonneg_right hk D.le)) (by positivity)
  refine ⟨chiDensity 257 z / (chiTotal 257 * gap s), chiDensity 257 w / (chiTotal 257 * gap s),
    le_trans (by norm_num) (low (by norm_num) z1), ?_, ratio (c := 17.5) (by norm_num) a b (by norm_num) (by norm_num)
      (exp_small (by norm_num) (by norm_num) (by norm_num)), fun a' b' => ⟨le_trans (by norm_num) (low (by norm_num)
      (z2 (a'.trans hz.1) (hz.2.trans b'))), ratio (c := 9.37) (by norm_num) a' b' (by norm_num) (by norm_num)
      (exp_small (by norm_num) (by norm_num) (by norm_num))⟩, fun x y hx xy hy => ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    rcases lt_or_ge s 31 with c | c
    · nlinarith [mul_le_mul_of_nonneg_left (g3 c) T.le]
    · nlinarith [mul_le_mul_of_nonneg_left g1 T.le, q2 (((ends_mem h.le).2.2 c).trans e)]
  · have i := (continuous_chiDensity 257).intervalIntegrable (μ := volume) x y
    have i1 := intervalIntegral.integral_mono_on xy intervalIntegrable_const i fun t ht => least ⟨hx.trans ht.1, ht.2.trans hy⟩
    have i2 := intervalIntegral.integral_mono_on xy i intervalIntegrable_const fun t ht => most ⟨hx.trans ht.1, ht.2.trans hy⟩
    rw [intervalIntegral.integral_const, smul_eq_mul] at i1 i2
    have eq : level s y - level s x = (∫ t in x..y, chiDensity 257 t) / (chiTotal 257 * gap s) := by
      rw [← div_div, ← chi_Ioc (by norm_num) (by linarith) xy, ← tail_sub (by norm_num) xy, level, level]; ring
    rw [eq, div_mul_eq_mul_div, div_mul_eq_mul_div]
    constructor <;> refine div_le_div_of_nonneg_right ?_ (by positivity) <;> linarith

end Glaze.Game.Fixed.Radius
