import Glaze.Game.Proof.Line.Target
/-! # The density of the radius against its mass, and its value on whole numbers -/
noncomputable section
set_option maxRecDepth 20000
set_option linter.unusedVariables false
set_option exponentiation.threshold 5000
namespace Glaze.Game.Line
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest Heavy
open Finset hiding image
open Cost.Leak (expNeg squared)
open scoped ENNReal
namespace Radius
open Cost.Leak (div_lower cast640 squared_near expNeg_near exp_lip)

def whole : ℝ := ∫ r in Set.Ioi 0, chiDensity 257 r
def peak : ℝ := (16 * exp (-1 / 2)) ^ 256
theorem density_eq (x : ℝ) : chiDensity 257 x = x ^ 256 * exp (-x ^ 2 / 2) := rfl
theorem density_nonneg (x : ℝ) : 0 ≤ chiDensity 257 x := mul_nonneg (Even.pow_nonneg (by decide) x) (exp_pos _).le
theorem measurable_density : Measurable fun x => ENNReal.ofReal (chiDensity 257 x) :=
  (Pingo.Scores.Proof.continuous_chiDensity 257).measurable.ennreal_ofReal
theorem whole_spec : 0 < whole ∧ ENNReal.ofReal whole = ∫⁻ r in Set.Ioi 0, ENNReal.ofReal (chiDensity 257 r) := by
  obtain ⟨-, -, h0, h1⟩ := polar_norms (n := 257) (by norm_num)
  rw [whole, integral_eq_lintegral_of_nonneg_ae (.of_forall density_nonneg) (Pingo.Scores.Proof.continuous_chiDensity 257).aestronglyMeasurable]
  exact ⟨ENNReal.toReal_pos h0 h1, ENNReal.ofReal_toReal h1⟩
theorem chi_eq : chiLaw 257 = (ENNReal.ofReal whole)⁻¹ • (volume.restrict (Set.Ioi 0)).withDensity fun r => ENNReal.ofReal (chiDensity 257 r) := by
  rw [whole_spec.2]; rfl
theorem peak_pos : 0 < peak := by unfold peak; positivity

/-- A lower bound on the density over an interval bounds the mass. -/
theorem part_le {lo hi c m : ℝ} {A : Set ℝ} (h0 : 0 ≤ lo) (le : lo ≤ hi) (sub : Set.Ioo lo hi ⊆ A) (hm : chiLaw 257 A = .ofReal m) (m0 : 0 ≤ m)
    (c0 : 0 ≤ c) (hc : ∀ s ∈ Set.Ioo lo hi, c ≤ chiDensity 257 s) : c * (hi - lo) ≤ m * whole := by
  have w := whole_spec.1
  have a : chiLaw 257 (Set.Ioo lo hi) ≤ .ofReal m := hm ▸ measure_mono sub
  rw [chi_eq, Measure.smul_apply, withDensity_apply _ measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
    Set.inter_eq_left.2 (show Set.Ioo lo hi ⊆ Set.Ioi 0 from fun s hs => h0.trans_lt hs.1), smul_eq_mul, mul_comm, ← div_eq_mul_inv,
    ENNReal.div_le_iff (ENNReal.ofReal_pos.2 w).ne' ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul m0] at a
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_mul c0, ← Real.volume_Ioo, ← setLIntegral_const]
  exact (setLIntegral_mono measurable_density fun s hs => ENNReal.ofReal_le_ofReal (hc s hs)).trans a

theorem below_le {x m : ℝ} {A : Set ℝ} (x1 : 1 ≤ x) (sub : Set.Ioo 0 x ⊆ A) (hm : chiLaw 257 A = .ofReal m) (m0 : 0 ≤ m) :
    chiDensity 257 x ≤ 2 ^ 10 * m * whole := by
  have d := density_nonneg x
  have := part_le (lo := 255 / 256 * x) (hi := x) (c := chiDensity 257 x / 4) (by positivity) (by linarith)
    (fun s hs => sub ⟨lt_of_le_of_lt (by positivity) hs.1, hs.2⟩) hm m0 (by positivity) fun s hs => by
      have p : (1 / 4 : ℝ) ≤ (255 / 256) ^ 256 := by norm_num
      have q : (255 / 256 * x) ^ 256 ≤ s ^ 256 := pow_le_pow_left₀ (by positivity) hs.1.le _
      have s0 : 0 < s := lt_of_le_of_lt (by positivity) hs.1
      have e : exp (-x ^ 2 / 2) ≤ exp (-s ^ 2 / 2) := exp_le_exp.2 (by clear p q; nlinarith [hs.2])
      have x0 : 0 ≤ x ^ 256 := by positivity
      rw [density_eq, density_eq, mul_div_right_comm]
      rw [mul_pow] at q
      refine mul_le_mul (le_trans ?_ q) e (exp_pos _).le (pow_nonneg s0.le _)
      rw [div_eq_inv_mul, ← one_div]; exact mul_le_mul_of_nonneg_right p x0
  generalize chiDensity 257 x = y at *
  nlinarith
theorem small_le {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) : chiDensity 257 x ≤ chiDensity 257 2 := by
  have a : chiDensity 257 x ≤ 1 := mul_le_one₀ (pow_le_one₀ x0 x1) (exp_pos _).le (exp_le_one_iff.2 (by nlinarith))
  have b := add_one_le_exp (-(1 / 2) : ℝ)
  have c : exp (-(2 : ℝ) ^ 2 / 2) = exp (-(1 / 2)) ^ 4 := by rw [← exp_nat_mul]; norm_num
  have d : (1 / 2 : ℝ) ^ 4 ≤ exp (-(1 / 2)) ^ 4 := pow_le_pow_left₀ (by norm_num) (by linarith) _
  rw [density_eq 2, c]
  exact a.trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_left d (by norm_num)))
theorem above_le {x m : ℝ} {A : Set ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 64) (sub : Set.Ioi x ⊆ A) (hm : chiLaw 257 A = .ofReal m) (m0 : 0 ≤ m) :
    chiDensity 257 x ≤ 2 ^ 10 * m * whole := by
  have d := density_nonneg x
  have w := whole_spec.1
  have := part_le (lo := x) (hi := x + 1 / 128) (c := chiDensity 257 x / 4) x0 (by linarith) (fun s hs => sub hs.1) hm m0 (by positivity) fun s hs => by
    have q : x ^ 256 ≤ s ^ 256 := pow_le_pow_left₀ x0 hs.1.le _
    have l := add_one_le_exp (-(3 / 4) : ℝ)
    have e : exp (-x ^ 2 / 2) * exp (-(3 / 4)) ≤ exp (-s ^ 2 / 2) := by rw [← exp_add]; exact exp_le_exp.2 (by clear q; nlinarith [hs.1, hs.2])
    have p := exp_pos (-x ^ 2 / 2)
    rw [density_eq, density_eq, mul_div_assoc]
    clear d
    exact mul_le_mul q (le_trans (by clear q; nlinarith) e) (by positivity) ((pow_nonneg x0 _).trans q)
  generalize chiDensity 257 x = y at *
  nlinarith [mul_nonneg m0 w.le]

/-- The radii that are allowed, and their mass. -/
def allowed (far : Bool) : Set ℝ := if far then (Set.Ico (endAt 0) (endAt 63))ᶜ else Set.univ
def mass (far : Bool) : ℝ := if far then 2⁻¹ ^ 77 else 1
theorem half_pow (k : ℕ) : (2⁻¹ : ℝ≥0∞) ^ k = .ofReal (2⁻¹ ^ k) := by
  rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
theorem mass_spec (far : Bool) : 2⁻¹ ^ 77 ≤ mass far ∧ mass far ≤ 1 ∧ MeasurableSet (allowed far) ∧ chiLaw 257 (allowed far) = .ofReal (mass far) := by
  cases far
  · exact ⟨by norm_num [mass], le_rfl, .univ, by simp [allowed, mass]⟩
  · exact ⟨le_rfl, by norm_num [mass], measurableSet_Ico.compl, Heavy.Scores.chi_beyond.trans (half_pow 77)⟩
theorem density_le (far : Bool) {x : ℝ} (hx : x ∈ allowed far) (x0 : 0 ≤ x) (x1 : x ≤ 64) : chiDensity 257 x ≤ 2 ^ 10 * mass far * whole := by
  obtain ⟨m0, -, -, hm⟩ := mass_spec far
  have m0 : 0 ≤ mass far := le_trans (by positivity) m0
  have low {y : ℝ} (h : y ≤ endAt 0) : Set.Ioo 0 y ⊆ allowed far := fun s hs => by
    unfold allowed; split_ifs
    · exact fun k => (hs.2.trans_le h).not_ge k.1
    · trivial
  rcases le_total x 1 with a | a
  · exact (small_le x0 a).trans (below_le (by norm_num) (low (le_trans (by norm_num) Prem.ends_mem.1)) hm m0)
  rcases le_total x (endAt 0) with b | b
  · exact below_le a (low b) hm m0
  refine above_le x0 x1 (fun s hs => ?_) hm m0
  unfold allowed at hx ⊢; split_ifs at hx ⊢
  · exact fun k => hx ⟨b, lt_trans hs k.2⟩
  · trivial
theorem peak_eq : peak = chiDensity 257 16 := by
  rw [peak, mul_pow, ← exp_nat_mul, density_eq]; norm_num
theorem peak_le : peak ≤ 2 ^ 10 * whole := by
  simpa [mass, ← peak_eq] using density_le false (x := 16) trivial (by norm_num) (by norm_num)

/-! ## On whole numbers -/
theorem mul_near {a b : ℕ} {S α β A B : ℝ} (hS : S = 2 ^ 640) (ha : |a - S * α| ≤ A) (hb : |b - S * β| ≤ B) (b1 : (b : ℝ) ≤ S) (α0 : 0 ≤ α) (α1 : α ≤ 64) :
    |((a * b / 2 ^ 640 : ℕ) : ℝ) - S * (α * β)| ≤ A + 64 * B + 1 := by
  have S0 : 0 < S := by rw [hS]; positivity
  have d := div_lower (a * b) (2 ^ 640) (by positivity)
  rw [cast640, ← hS, Nat.cast_mul] at d
  have b0 : (0 : ℝ) ≤ b / S := by positivity
  have b2 : (b : ℝ) / S ≤ 1 := (div_le_one S0).2 b1
  have e : (a : ℝ) * b / S - S * (α * β) = (a - S * α) * (b / S) + α * (b - S * β) := by field_simp; ring
  have k : |(a : ℝ) * b / S - S * (α * β)| ≤ A + 64 * B := by
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_of_nonneg b0]; exact (mul_le_of_le_one_right (abs_nonneg _) b2).trans ha
    · rw [abs_mul, abs_of_nonneg α0]; exact mul_le_mul α1 hb (abs_nonneg _) (by norm_num)
  rw [abs_le] at k ⊢
  constructor <;> linarith [d.1, d.2]
theorem fix_toNat {x S : ℝ} (hS : S = 2 ^ 640) (x0 : 0 ≤ x) : S * x - 1 ≤ ((fix 640 x).toNat : ℝ) ∧ ((fix 640 x).toNat : ℝ) ≤ S * x := by
  have : (((fix 640 x).toNat : ℤ) : ℝ) = (fix 640 x : ℝ) := by
    rw [Int.toNat_of_nonneg (show 0 ≤ fix 640 x from Int.floor_nonneg.2 (by positivity))]
  rw [Int.cast_natCast] at this
  rw [this, fix, ← hS]
  exact ⟨(Int.sub_one_lt_floor _).le, Int.floor_le _⟩
theorem height_near {b : ℤ} {x S : ℝ} (hS : S = 2 ^ 640) (x0 : 0 ≤ x) (x1 : x ≤ 64) (lo : (b : ℝ) ≤ S * x) (hi : S * x < b + 1) :
    |(height b : ℝ) - S * (chiDensity 257 x / peak)| ≤ 2 ^ 41 := by
  have S0 : 0 < S := by rw [hS]; positivity
  obtain ⟨r, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ b by
    have : (-1 : ℝ) < b := by nlinarith
    have : -1 < b := by exact_mod_cast this
    omega)
  rw [Int.cast_natCast] at lo hi
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = r ^ 2 / 2 ^ 649 := ⟨_, rfl⟩
  have eq : ((r : ℤ) ^ 2 / 2 ^ 649).toNat = q := by rw [hq]; norm_cast
  have d := div_lower (r ^ 2) (2 ^ 649) (by positivity)
  rw [← hq, show ((2 ^ 649 : ℕ) : ℝ) = 512 * S by rw [hS]; norm_num, Nat.cast_pow] at d
  have r0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have g : (r : ℝ) ^ 2 / (512 * S) ≤ S * (x ^ 2 / 512) ∧ S * (x ^ 2 / 512) - 1 ≤ (r : ℝ) ^ 2 / (512 * S) := by
    rw [div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]
    have : S * x ≤ S * 64 := mul_le_mul_of_nonneg_left x1 S0.le
    constructor <;> nlinarith
  have q1 : q ≤ 2 ^ 650 := by
    have : (q : ℝ) ≤ S * 8 := d.2.trans (g.1.trans (mul_le_mul_of_nonneg_left (by nlinarith) S0.le))
    rw [hS] at this
    have : (q : ℝ) ≤ (2 ^ 650 : ℕ) := this.trans (by norm_num)
    exact_mod_cast this
  obtain ⟨X1, X⟩ := expNeg_near q
  have X := X q1
  rw [← hS] at X
  have lip := mul_le_mul_of_nonneg_left (exp_lip (a := q / S) (b := x ^ 2 / 512) (by positivity) (by positivity)) S0.le
  have gap : S * |(q : ℝ) / S - x ^ 2 / 512| ≤ 2 := by
    rw [← abs_of_pos S0, ← abs_mul, abs_of_pos S0, mul_sub, mul_div_cancel₀ _ S0.ne', abs_le]
    constructor <;> linarith [d.1, d.2, g.1, g.2]
  have lip := lip.trans gap
  rw [← abs_of_pos S0, ← abs_mul, abs_of_pos S0, mul_sub] at lip
  have X2 : |(expNeg q : ℝ) - S * exp (-(x ^ 2 / 512))| ≤ 2 ^ 24 + 2 := (abs_sub_le _ _ _).trans (add_le_add X lip)
  have w1 : exp (-(x ^ 2 / 512)) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
  have w0 := exp_pos (-(x ^ 2 / 512))
  have p₁ := mul_near hS (a := r) (α := x) (A := 1) (abs_le.2 ⟨by linarith, by linarith⟩) X2 (by rw [hS]; exact_mod_cast X1) x0 x1
  have c1 : exp (1 / 2) / 16 ≤ 1 := by
    have : exp (1 / 2) ≤ exp 1 := exp_le_exp.2 (by norm_num)
    linarith [exp_one_lt_d9]
  have c := fix_toNat hS (x := exp (1 / 2) / 16) (by positivity)
  have p₂ := mul_near hS p₁ (b := (fix 640 (exp (1 / 2) / 16)).toNat) (β := exp (1 / 2) / 16) (B := 1) (abs_le.2 ⟨by linarith [c.1], by linarith [c.2]⟩)
    (c.2.trans (mul_le_of_le_one_right S0.le c1)) (by positivity) (by nlinarith)
  have y1 : x * exp (-(x ^ 2 / 512)) * (exp (1 / 2) / 16) ≤ 1 := by
    have l := add_one_le_exp (x ^ 2 / 512 - 1 / 2)
    have e : exp (x ^ 2 / 512 - 1 / 2) * (exp (-(x ^ 2 / 512)) * exp (1 / 2)) = 1 := by rw [← exp_add, ← exp_add]; simp
    have : x / 16 ≤ exp (x ^ 2 / 512 - 1 / 2) := by nlinarith [sq_nonneg (x - 16)]
    have := mul_le_mul_of_nonneg_right this (mul_pos w0 (exp_pos (1 / 2))).le
    linarith
  have pw : (x * exp (-(x ^ 2 / 512)) * (exp (1 / 2) / 16)) ^ 2 ^ 8 = chiDensity 257 x / peak := by
    have e : exp (1 / 2) / 16 = (16 * exp (-1 / 2))⁻¹ := by rw [neg_div, exp_neg]; field_simp
    rw [e, density_eq, peak, show 2 ^ 8 = 256 from rfl, mul_pow, mul_pow, inv_pow, ← exp_nat_mul, div_eq_mul_inv (_ * _)]
    congr 3; push_cast; ring
  rw [height, eq, Int.toNat_natCast, ← pw]
  generalize r * expNeg q / 2 ^ 640 * (fix 640 (exp (1 / 2) / 16)).toNat / 2 ^ 640 = z at *
  have y0 : 0 ≤ x * exp (-(x ^ 2 / 512)) * (exp (1 / 2) / 16) := by positivity
  generalize x * exp (-(x ^ 2 / 512)) * (exp (1 / 2) / 16) = y at *
  have one : |((min z (2 ^ 640) : ℕ) : ℝ) - S * y| ≤ 2 ^ 32 := by
    have := mul_le_of_le_one_right S0.le y1
    rw [Nat.cast_min, cast640, ← hS]
    rw [abs_le] at p₂ ⊢
    rcases le_total (z : ℝ) S with k | k
    · rw [min_eq_left k]; constructor <;> linarith [p₂.1, p₂.2]
    · rw [min_eq_right k]; constructor <;> linarith [p₂.1, p₂.2]
  exact (squared_near _ hS (min_le_right _ _) y0 y1 one 8).2.trans (by norm_num)
theorem chance_close {a b : ℕ} {t η : ℝ} (hb : 0 < b) (t0 : 0 ≤ t) (t1 : t ≤ 1) (h : |(a : ℝ) / b - t| ≤ η) :
    chance a b true ≤ .ofReal t + .ofReal η ∧ .ofReal t ≤ chance a b true + .ofReal η := by
  have η0 := (abs_nonneg _).trans h
  have b0 : (0 : ℝ) < b := by exact_mod_cast hb
  have e : chance a b true = .ofReal (min (a / b) 1) := by
    rw [chance_apply hb, ENNReal.ofReal_min, ENNReal.ofReal_div_of_pos b0, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  rw [e, ← ENNReal.ofReal_add t0 η0, ← ENNReal.ofReal_add (by positivity) η0]
  rw [abs_le] at h
  refine ⟨ENNReal.ofReal_le_ofReal ((min_le_left ..).trans (by linarith)), ENNReal.ofReal_le_ofReal ?_⟩
  rcases le_total ((a : ℝ) / b) 1 with k | k
  · rw [min_eq_left k]; linarith
  · rw [min_eq_right k]; linarith

end Radius
end Glaze.Game.Line
