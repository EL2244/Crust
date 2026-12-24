import Pingo.Bound.Proof.Size.Poly
import Pingo.Bound.Proof.Size.Cells
import Pingo.Scores.Proof.Rounding
/-! # The masses of an honest score

A score, and its negative, lie under `⌊G + U⌋` for a normal value `G` and a uniform value `U` in `[0, 1]`. -/
set_option exponentiation.threshold 400
noncomputable section
namespace Pingo.Bound.Size
open MeasureTheory ProbabilityTheory Real Set Polynomial Common Pingo.Coin JointTest.Proof
open Pingo.Scores (even coins score pi1 toGrid nu offset)
open Pingo.Scores.Proof
open scoped ENNReal NNReal

/-- The mean of `g ⌊G + U⌋`. -/
def rounded (μ : ℝ) (v : ℝ≥0) (g : ℤ → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ u in Icc 0 1, ∫⁻ y, g ⌊y + u⌋ ∂gaussianReal μ v

lemma up_near {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : x - 1 / 2 ^ 8 ≤ Scores.up x ∧ Scores.up x ≤ x := by
  have d := delta_mem
  constructor
  · have a := (abs_le.1 (abs_exp_sub_one_sub_id_le (x := delta) (by rw [abs_of_pos delta_pos]; linarith))).2
    have b := add_one_le_exp (delta * x)
    rw [Scores.up, le_div_iff₀ expm1_pos]
    rcases le_total (x - 1 / 2 ^ 8) 0 with c | c
    · nlinarith [expm1_pos, mul_nonneg delta_pos.le h0]
    · nlinarith [mul_le_mul_of_nonneg_left (show exp delta - 1 ≤ delta + delta ^ 2 by linarith) c, mul_nonneg delta_pos.le h0]
  · have := convexOn_exp.2 (mem_univ delta) (mem_univ 0) h0 (sub_nonneg.2 h1) (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] at this
    rw [Scores.up, div_le_iff₀ expm1_pos, mul_comm delta]
    linarith

lemma toGrid_le (Y : ℝ) {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    toGrid Y w ≤ ⌊Y + (1 - w)⌋ ∧ -toGrid Y w ≤ ⌊-Y + 1 / 2 ^ 8 + w⌋ := by
  obtain ⟨a, b⟩ := up_near (Int.fract_nonneg Y) (Int.fract_lt_one Y).le
  have e := Int.floor_add_fract Y
  have f := Int.fract_lt_one Y
  have f0 := Int.fract_nonneg Y
  unfold toGrid
  split_ifs with c <;> constructor <;> rw [Int.le_floor] <;> push_cast <;> linarith

lemma even_eq : even 0 1 = volume.restrict (Icc 0 1) := by
  simp [even, ProbabilityTheory.cond, Measure.restrict_congr_set Ico_ae_eq_Icc]

lemma lintegral_flip (F : ℝ → ℝ≥0∞) : ∫⁻ w in Icc 0 1, F (1 - w) = ∫⁻ u in Icc 0 1, F u := by
  rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc,
    ← lintegral_sub_left_eq_self ((Icc 0 1).indicator F) 1]
  exact lintegral_congr fun w => by simp only [indicator, mem_Icc, sub_nonneg, sub_le_self_iff, and_comm]

lemma map_affine (m a c : ℝ) (v : ℝ≥0) :
    (gaussianReal m v).map (fun θ => a * θ + c) = gaussianReal (a * m + c) (.mk (a ^ 2) (sq_nonneg _) * v) := by
  rw [← gaussianReal_map_add_const, ← gaussianReal_map_const_mul, Measure.map_map (by fun_prop) (by fun_prop)]; rfl

lemma measurable_floor (g : ℤ → ℝ≥0∞) : Measurable fun p : ℝ × ℝ => g ⌊p.1 + p.2⌋ :=
  (Measurable.of_discrete (f := g)).comp (Measurable.floor (by fun_prop))

lemma pi1_le {B a c : ℝ} {f : ℤ → ℤ} {ψ : ℝ → ℝ} (mψ : Measurable ψ)
    (hψ : ∀ F : ℝ → ℝ≥0∞, ∫⁻ w in Icc 0 1, F (ψ w) = ∫⁻ u in Icc 0 1, F u)
    (h : ∀ θ x, |x.1.1| ≤ 2⁻¹ ^ 11 → |x.1.2| ≤ 2⁻¹ ^ 11 → x.2 ∈ Icc (0 : ℝ) 1 → f (score θ x) ≤ ⌊a * θ + c + ψ x.2⌋)
    {g : ℤ → ℝ≥0∞} (hg : Monotone g) : mean ((pi1 B).map f) g ≤
      rounded (a * (-B ^ 2 / 2) + c) (.mk (a ^ 2) (sq_nonneg _) * (B ^ 2).toNNReal) g := by
  have m : Measurable fun p : ℝ × ℝ => g ⌊a * p.1 + c + ψ p.2⌋ :=
    (measurable_floor g).comp (by fun_prop : Measurable fun p : ℝ × ℝ => (a * p.1 + c, ψ p.2))
  have w : ∀ᵐ x ∂coins, x.2 ∈ Icc (0 : ℝ) 1 := (measurePreserving_snd (ν := even 0 1)).quasiMeasurePreserving.ae
    (by rw [even_eq]; exact ae_restrict_mem measurableSet_Icc)
  rw [mean_map, pi1, mean_mix _ measurable_scoreLaw, rounded, ← hψ, ← map_affine]
  simp only [mean_scoreLaw]
  calc _ ≤ ∫⁻ θ, ∫⁻ u, g ⌊a * θ + c + ψ u⌋ ∂even 0 1 ∂gaussianReal (-B ^ 2 / 2) (B ^ 2).toNNReal := by
        refine lintegral_mono fun θ => ?_
        rw [← (measurePreserving_snd (μ := (even (-2⁻¹ ^ 11) (2⁻¹ ^ 11)).prod (even (-2⁻¹ ^ 11) (2⁻¹ ^ 11)))
          (ν := even 0 1)).lintegral_comp (f := fun u => g ⌊a * θ + c + ψ u⌋)
          (m.comp measurable_prodMk_left)]
        exact lintegral_mono_ae ((ae_coins.and w).mono fun x hx => hg (h θ x hx.1.1 hx.1.2 hx.2))
    _ = _ := by
        rw [lintegral_lintegral_swap m.aemeasurable, even_eq]
        exact lintegral_congr fun u => (lintegral_map (f := fun y => g ⌊y + ψ u⌋)
          ((measurable_floor g).comp measurable_prodMk_right) (by fun_prop)).symm

/-- The variance `(b/2¹⁴)²`. -/
def var (b : ℕ) : ℝ≥0 := (b / 2 ^ 14) ^ 2

lemma var_eq {B a : ℝ} {b : ℕ} (hB : B = b / varpi) (ha : a ^ 2 = 1 / delta ^ 2) :
    .mk (a ^ 2) (sq_nonneg _) * (B ^ 2).toNNReal = var b := by
  have := delta_pos
  ext
  rw [NNReal.coe_mul, NNReal.coe_mk, Real.coe_toNNReal _ (sq_nonneg B), var, ha, hB, varpi]
  push_cast
  field_simp

lemma half_sq {B : ℝ} {b : ℕ} (hB : B = b / varpi) : B ^ 2 / 2 / delta = (b : ℝ) ^ 2 * log 2 / 2 ^ 37 := by
  have := delta_pos
  rw [hB, varpi]; field_simp; rw [delta]; ring

lemma sub_le_cast (a b : ℕ) : (a : ℝ) - b ≤ (a - b : ℕ) := by
  rw [sub_le_iff_le_add]; exact_mod_cast le_tsub_add

lemma le_div_succ {x : ℝ} {n d : ℕ} (d0 : 0 < d) (h : x * d ≤ n) : x ≤ (n / d + 1 : ℕ) := by
  have a : (n : ℝ) ≤ d * (n / d + 1 : ℕ) := by exact_mod_cast (Nat.lt_mul_div_succ n d0).le
  exact le_of_mul_le_mul_right (by linarith) (show (0 : ℝ) < d by positivity)

lemma plus_le {B : ℝ} {b : ℕ} (hB : B = b / varpi) {g : ℤ → ℝ≥0∞} (hg : Monotone g) :
    mean (pi1 B) g ≤ rounded (meanPlus b / 2 ^ 30) (var b) g := by
  have d := delta_pos
  have c : 1 / 2 ^ 10 ≤ (meanPlus b : ℝ) / 2 ^ 30 + B ^ 2 / 2 / delta := by
    have a : ((b ^ 2 * 6931471803 / (10 ^ 10 * 2 ^ 7) : ℕ) : ℝ) ≤ (b ^ 2 * 6931471803 : ℕ) / (10 ^ 10 * 2 ^ 7 : ℕ) := Nat.cast_div_le
    have := mul_le_mul_of_nonneg_left log_two_gt_d9.le (sq_nonneg (b : ℝ))
    rw [half_sq hB, meanPlus, Int.cast_sub, Int.cast_natCast]
    push_cast at a ⊢
    linarith
  have := pi1_le (B := B) (a := 1 / delta) (c := meanPlus b / 2 ^ 30 + B ^ 2 / 2 / delta) (f := id) (ψ := (1 - ·)) (by fun_prop)
    lintegral_flip (fun θ x h1 h2 h3 => (toGrid_le _ h3.1 h3.2).1.trans (Int.floor_mono (by
      rw [one_div_mul_eq_div, nu]; linarith [(abs_le.1 h1).2, (abs_le.1 h2).2, offset_mem.1]))) hg
  rwa [PMF.map_id, var_eq hB (by ring), show 1 / delta * (-B ^ 2 / 2) + (meanPlus b / 2 ^ 30 + B ^ 2 / 2 / delta) =
    (meanPlus b : ℝ) / 2 ^ 30 by ring] at this

lemma minus_le {B : ℝ} {b : ℕ} (hB : B = b / varpi) {g : ℤ → ℝ≥0∞} (hg : Monotone g) :
    mean ((pi1 B).map Neg.neg) g ≤ rounded (meanMinus b / 2 ^ 30) (var b) g := by
  have d := delta_pos
  have c : 1 / 2 ^ 10 + 1 / 2 ^ 8 + 1 / 2 ^ 30 ≤ (meanMinus b : ℝ) / 2 ^ 30 - B ^ 2 / 2 / delta := by
    have a := le_div_succ (x := (b : ℝ) ^ 2 * log 2 / 2 ^ 7) (n := b ^ 2 * 6931471808) (d := 10 ^ 10 * 2 ^ 7) (by norm_num) (by
      push_cast; linarith [mul_le_mul_of_nonneg_left log_two_lt_d9.le (sq_nonneg (b : ℝ))])
    rw [half_sq hB, meanMinus, Int.cast_add, Int.cast_natCast]
    generalize ((b ^ 2 * 6931471808 / (10 ^ 10 * 2 ^ 7) + 1 : ℕ) : ℝ) = u at a
    push_cast
    linarith
  have := pi1_le (B := B) (a := -(1 / delta)) (c := meanMinus b / 2 ^ 30 - B ^ 2 / 2 / delta) (f := Neg.neg) (ψ := id)
    measurable_id (fun _ => rfl) (fun θ x h1 h2 h3 => (toGrid_le _ h3.1 h3.2).2.trans (Int.floor_mono (by
      rw [neg_mul, one_div_mul_eq_div, nu, id]; linarith [(abs_le.1 h1).1, (abs_le.1 h2).1, offset_mem.2]))) hg
  rwa [var_eq hB (by ring), show -(1 / delta) * (-B ^ 2 / 2) + (meanMinus b / 2 ^ 30 - B ^ 2 / 2 / delta) =
    (meanMinus b : ℝ) / 2 ^ 30 by ring] at this

/-- The values below `lo`, the `n` values from `lo` on, and the values above. -/
lemma rounded_le (μ : ℝ) (v : ℝ≥0) (lo : ℤ) (n : ℕ) {s t : ℝ} (s0 : 0 ≤ s) (t0 : 0 ≤ t) {g : ℤ → ℝ≥0∞} {K : ℝ≥0∞}
    (hg : Monotone g) (hK : ∀ x, g x ≤ K * ex x) : rounded μ v g ≤
      .ofReal (exp (μ * -s + v * (-s) ^ 2 / 2 + s * lo)) * g lo +
      ∑ j ∈ Finset.range n, (∫⁻ u in Icc 0 1, gaussianReal μ v (Icc ((lo + j : ℤ) - u) ((lo + j : ℤ) + 1 - u))) * g (lo + j) +
      K * .ofReal (exp (μ * (delta + t) + v * (delta + t) ^ 2 / 2 + (delta + t * (1 - (lo + n))))) := by
  have pt (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (y : ℝ) : g ⌊y + u⌋ ≤ .ofReal (exp (-s * y + s * lo)) * g lo +
      ∑ j ∈ Finset.range n, (Icc ((lo + j : ℤ) - u) ((lo + j : ℤ) + 1 - u)).indicator 1 y * g (lo + j) +
      K * .ofReal (exp ((delta + t) * y + (delta + t * (1 - (lo + n))))) := by
    have f1 := Int.floor_le (y + u)
    have f2 := Int.lt_floor_add_one (y + u)
    rcases lt_or_ge ⌊y + u⌋ lo with c | c
    · have : (⌊y + u⌋ : ℝ) + 1 ≤ lo := by exact_mod_cast c
      refine le_add_right (le_add_right ((hg c.le).trans (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 (one_le_exp ?_)))))
      nlinarith [hu.1]
    rcases lt_or_ge ⌊y + u⌋ (lo + n) with d | d
    · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 c)
      have e : ⌊y + u⌋ = lo + j := by omega
      refine le_add_right (le_add_left (le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le)
        (Finset.mem_range.2 (show j < n by omega)))))
      rw [← e, indicator_of_mem (mem_Icc.2 ⟨by linarith, by linarith⟩), Pi.one_apply, one_mul]
    · have : (lo : ℝ) + n ≤ ⌊y + u⌋ := by exact_mod_cast d
      refine le_add_left ((hK _).trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal (exp_le_exp.2 ?_)) _))
      nlinarith [hu.2, delta_pos]
  have mm (j : ℕ) : Measurable fun u : ℝ => gaussianReal μ v (Icc ((lo + j : ℤ) - u) ((lo + j : ℤ) + 1 - u)) :=
    measurable_measure_prodMk_left (s := {p : ℝ × ℝ | (lo + j : ℤ) - p.1 ≤ p.2} ∩ {p | p.2 ≤ (lo + j : ℤ) + 1 - p.1})
      ((measurableSet_le (by fun_prop) (by fun_prop)).inter (measurableSet_le (by fun_prop) (by fun_prop)))
  refine (setLIntegral_mono' measurableSet_Icc fun u hu => lintegral_mono (pt u hu)).trans (le_of_eq ?_)
  have inner (u : ℝ) : ∫⁻ y, .ofReal (exp (-s * y + s * lo)) * g lo +
      ∑ j ∈ Finset.range n, (Icc ((lo + j : ℤ) - u) ((lo + j : ℤ) + 1 - u)).indicator 1 y * g (lo + j) +
      K * .ofReal (exp ((delta + t) * y + (delta + t * (1 - (lo + n))))) ∂gaussianReal μ v =
      .ofReal (exp (μ * -s + v * (-s) ^ 2 / 2 + s * lo)) * g lo +
      ∑ j ∈ Finset.range n, gaussianReal μ v (Icc ((lo + j : ℤ) - u) ((lo + j : ℤ) + 1 - u)) * g (lo + j) +
      K * .ofReal (exp (μ * (delta + t) + v * (delta + t) ^ 2 / 2 + (delta + t * (1 - (lo + n))))) := by
    have mi (j : ℕ) : Measurable fun y : ℝ => (Icc ((lo + j : ℤ) - u) ((lo + j : ℤ) + 1 - u)).indicator (1 : ℝ → ℝ≥0∞) y :=
      measurable_one.indicator measurableSet_Icc
    rw [lintegral_add_right _ (by fun_prop), lintegral_add_left (by fun_prop), lintegral_mul_const _ (by fun_prop),
      lintegral_const_mul _ (by fun_prop), lintegral_exp, lintegral_exp, lintegral_finset_sum _ fun j _ => (mi j).mul_const _]
    simp only [lintegral_mul_const _ (mi _), lintegral_indicator_one measurableSet_Icc]
  simp only [inner]
  rw [lintegral_add_right _ measurable_const, lintegral_add_left measurable_const,
    lintegral_finset_sum _ fun j _ => (mm j).mul_const _]
  simp only [lintegral_mul_const _ (mm _), setLIntegral_const, volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]

/-! ## The numbers -/

lemma expNeg_le (n : ℕ) {d : ℕ} (d0 : 0 < d) : exp (-(n / d)) * 2 ^ 192 ≤ expNeg n d := by
  set y : ℝ := n / (d * 2 ^ 16) with hy
  have step (t : ℕ) (k : ℕ) : exp (-y) * 2 ^ 192 ≤ t → exp (-y) ^ 2 ^ k * 2 ^ 192 ≤
      (Nat.rec t (fun _ t => ((t.pow 2).shiftRight 192).succ) k : ℕ) := fun h => by
    induction k with
    | zero => simpa using h
    | succ k ih =>
      refine (le_div_succ (n := Nat.pow _ 2) (d := 2 ^ 192) (by positivity) ?_).trans_eq
        (congrArg (fun x : ℕ => ((x + 1 : ℕ) : ℝ)) (Nat.shiftRight_eq_div_pow _ _).symm)
      rw [Nat.pow_eq, Nat.cast_pow, pow_succ 2 k, pow_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc, ← sq, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) ih 2
  have e : exp (-(n / d)) = exp (-y) ^ 2 ^ 16 := by
    rw [← exp_nat_mul, hy]; congr 1; push_cast; field_simp; norm_num
  rw [e, expNeg, force_eq]
  refine step _ 16 (le_div_succ (by positivity) ?_)
  have a := mul_le_mul_of_nonneg_right (exp_neg_le (show 0 ≤ y by positivity)) (show (0 : ℝ) ≤ 2 * (d * 2 ^ 16) ^ 2 by positivity)
  have b := sub_le_cast (2 * (d * 2 ^ 16) ^ 2 + n ^ 2) (2 * n * (d * 2 ^ 16))
  have c : (1 - y + y ^ 2 / 2) * (2 * (d * 2 ^ 16) ^ 2) = 2 * (d * 2 ^ 16) ^ 2 + n ^ 2 - 2 * n * (d * 2 ^ 16) := by
    rw [hy]; field_simp; ring
  rw [Nat.cast_mul _ (2 ^ 192)]
  generalize ((2 * (d * 2 ^ 16) ^ 2 + n ^ 2 - 2 * n * (d * 2 ^ 16) : ℕ) : ℝ) = u at b
  push_cast at b ⊢
  linarith

lemma normal_le {b z : ℕ} (b0 : 0 < b) {μ n : ℝ} (hz : (n - μ) ^ 2 = (z : ℝ) ^ 2 / 2 ^ 60) :
    gaussianPDFReal μ (var b) n * (1 + ((n - μ) / var b) ^ 2 / 12 + ((n - μ) / var b) ^ 4 / 288 - 1 / (2 * var b) / 6 +
      (1 / (2 * var b)) ^ 2 / 18) * 2 ^ 128 ≤ normal b z := by
  have B : (0 : ℝ) < b := by positivity
  have v : (var b : ℝ) = (b / 2 ^ 14) ^ 2 := by simp [var]
  have e := expNeg_le (z ^ 2) (d := 2 ^ 33 * b ^ 2) (by positivity)
  have p : gaussianPDFReal μ (var b) n * b ≤ 0.398942281 * 2 ^ 14 * exp (-((z ^ 2 : ℕ) / (2 ^ 33 * b ^ 2 : ℕ))) := by
    have r : (√(2 * π))⁻¹ ≤ 0.398942281 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      exact le_sqrt_of_sq_le (by linarith [pi_gt_d20])
    rw [gaussianPDFReal, v, sqrt_mul (by positivity), sqrt_sq (by positivity), neg_div, hz,
      show (z : ℝ) ^ 2 / 2 ^ 60 / (2 * (b / 2 ^ 14) ^ 2) = (z ^ 2 : ℕ) / (2 ^ 33 * b ^ 2 : ℕ) by push_cast; field_simp; norm_num, mul_inv,
      mul_right_comm, show (√(2 * π))⁻¹ * ((b : ℝ) / 2 ^ 14)⁻¹ * b = (√(2 * π))⁻¹ * 2 ^ 14 by field_simp]
    gcongr
  have k := sub_le_cast (73728 * b ^ 8 + 384 * z ^ 2 * b ^ 4 + z ^ 4 + 2 ^ 66 * b ^ 4) (12288 * 2 ^ 27 * b ^ 6)
  have κ : (1 + ((n - μ) / var b) ^ 2 / 12 + ((n - μ) / var b) ^ 4 / 288 - 1 / (2 * var b) / 6 + (1 / (2 * var b)) ^ 2 / 18) *
      (73728 * (b : ℝ) ^ 8) = 73728 * b ^ 8 + 384 * z ^ 2 * b ^ 4 + z ^ 4 + 2 ^ 66 * b ^ 4 - 12288 * 2 ^ 27 * b ^ 6 := by
    rw [show ((n - μ) / var b) ^ 4 = (((n - μ) / var b) ^ 2) ^ 2 by ring, div_pow, hz, v]; field_simp; ring
  rw [normal, force_eq]
  refine le_div_succ (by positivity) ?_
  generalize (73728 * b ^ 8 + 384 * z ^ 2 * b ^ 4 + z ^ 4 + 2 ^ 66 * b ^ 4 - 12288 * 2 ^ 27 * b ^ 6 : ℕ) = N at k
  generalize (1 + ((n - μ) / var b) ^ 2 / 12 + ((n - μ) / var b) ^ 4 / 288 - 1 / (2 * var b) / 6 + (1 / (2 * var b)) ^ 2 / 18 : ℝ) =
    c at κ
  generalize expNeg (z ^ 2) (2 ^ 33 * b ^ 2) = T at e
  have k' : c * (73728 * (b : ℝ) ^ 8) ≤ N := by rw [κ]; push_cast at k; linarith
  have q := mul_le_mul_of_nonneg_right (p.trans (show _ ≤ 0.398942281 * 2 ^ 14 * ((T : ℝ) / 2 ^ 192) by
    gcongr; rwa [le_div_iff₀ (by positivity)])) (N.cast_nonneg (α := ℝ))
  have := mul_le_mul_of_nonneg_left k' (mul_nonneg (gaussianPDFReal_nonneg μ (var b) n) B.le)
  push_cast
  linarith

lemma covers_of {p : PMF ℤ} {P P' : ℕ[X]} {lo : ℤ} {η : ℝ≥0∞} (hlo : lo ≤ 32) (t : Tilts 0 P P') (s : P'.eval 1 < 2 ^ 129)
    (hη : η ≤ 2⁻¹) (h : ∀ g K, Monotone g → (∀ x, g x ≤ K * ex x) → 2 ^ 128 * mean p g ≤ act P g lo + K * (η * 2 ^ 128)) :
    Covers p P lo (2 ^ 128) (3 * 2 ^ 128) η := by
  refine ⟨_, mul_le_mul_right (le_mul_of_one_le_left' (by norm_num)) _, ?_, h⟩
  have a : ex lo ≤ 5 / 4 := by
    refine (ex_mono hlo).trans ?_
    rw [ex, ← ENNReal.ofReal_ofNat 5, ← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_div_of_pos (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ((exp_bound_div_one_sub_of_interval (by positivity [delta_pos]) ?_).trans ?_)
    · push_cast; linarith [delta_mem.2]
    · rw [div_le_iff₀ (by push_cast; linarith [delta_mem.2])]; push_cast; linarith [delta_mem.2]
  have b : act P ex 0 ≤ 2 ^ 129 := t.act_le.trans (by exact_mod_cast s.le)
  rw [← add_zero lo, act_ex]
  calc _ ≤ (5 / 4 * 2 ^ 129 + 2⁻¹ * 2 ^ 128 : ℝ≥0∞) := by gcongr
    _ = (5 / 4 * 2 + 2⁻¹) * 2 ^ 128 := by ring
    _ = _ := by
      congr 1
      rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness)]
      norm_num

lemma ofReal_exp_le {x : ℝ} {k : ℕ} (h : x ≤ -(k * 0.6931471808)) : ENNReal.ofReal (exp x) ≤ 2⁻¹ ^ k := by
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos two_pos, ← ENNReal.ofReal_pow (by norm_num), ← exp_log two_pos,
    ← exp_neg, ← exp_nat_mul]
  exact ENNReal.ofReal_le_ofReal (exp_le_exp.2 (by nlinarith [log_two_lt_d9, k.cast_nonneg (α := ℝ)]))

/-- What `honestPack` passes on. -/
lemma honestPack_spec {p : PMF ℤ} {b K : ℕ} {M : ℤ} {next : ℕ → ℕ → Bool} (b1 : 15 * 2 ^ 14 ≤ b) (b2 : b ≤ 45 * 2 ^ 14)
    (hp : ∀ g, Monotone g → mean p g ≤ rounded (M / 2 ^ 30) (var b) g) (h : honestPack b K M next = true) :
    ∃ P P', Covers p P (least b M) (2 ^ 128) (3 * 2 ^ 128) (2⁻¹ ^ 136) ∧ Tilts 0 P P' ∧ P.eval 1 < 2 ^ 129 ∧
      P'.eval 1 < 2 ^ 129 ∧ next (P.eval (2 ^ K)) (P'.eval (2 ^ K)) = true := by
  simp only [honestPack, feed_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨m1, m2⟩, go⟩ := h
  set n := 21 * (b / 2 ^ 14) + 1 with hn
  obtain ⟨P', t, s, s', go⟩ := spread_spec (P := monomial 0 (2 ^ 108) + poly (honest b M) n) (by simpa using go)
  refine ⟨_, P', covers_of (by omega) t s' (pow_le_of_le_one zero_le (by simp) (by norm_num)) fun g K hg hK => ?_, t, s, s', go⟩
  set σ : ℝ := b / 2 ^ 14 with hσ
  set μ : ℝ := M / 2 ^ 30 with hμ
  have v : (var b : ℝ) = σ ^ 2 := by simp [var, hσ]
  have σ1 : 15 ≤ σ := by rw [hσ, le_div_iff₀ (by positivity)]; exact_mod_cast b1
  have σ2 : σ ≤ 45 := by rw [hσ, div_le_iff₀ (by positivity)]; exact_mod_cast b2
  have μ1 : μ ≤ 10 := by rw [hμ, div_le_iff₀ (by positivity)]; exact_mod_cast m1
  have s1 : ((b / 2 ^ 14 : ℕ) : ℝ) ≤ σ ∧ σ ≤ (b / 2 ^ 14 : ℕ) + 1 :=
    ⟨Nat.cast_div_le.trans_eq (by rw [hσ]; norm_num),
      (le_div_succ (x := σ) (n := b) (d := 2 ^ 14) (by norm_num) (by rw [hσ]; push_cast; linarith)).trans_eq (Nat.cast_succ _)⟩
  have l1 : ((M / 2 ^ 30 : ℤ) : ℝ) ≤ μ ∧ μ ≤ (M / 2 ^ 30 : ℤ) + 1 := by
    have a := Int.ediv_mul_le M (show (2 : ℤ) ^ 30 ≠ 0 by norm_num)
    have c := (Int.lt_ediv_add_one_mul_self M (show (0 : ℤ) < 2 ^ 30 by norm_num)).le
    rw [hμ, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    exact ⟨by exact_mod_cast a, by exact_mod_cast c⟩
  have lo : (least b M : ℝ) = (M / 2 ^ 30 : ℤ) - 6 * (b / 2 ^ 14 : ℕ) := by rw [least, Int.cast_sub, Int.cast_mul, Int.cast_natCast]; simp
  have nn : (n : ℝ) = 21 * (b / 2 ^ 14 : ℕ) + 1 := by rw [hn, Nat.cast_add, Nat.cast_mul]; simp
  generalize ((b / 2 ^ 14 : ℕ) : ℝ) = s₀ at s1 lo nn
  generalize ((M / 2 ^ 30 : ℤ) : ℝ) = m₀ at l1 lo
  have σ0 : 0 < σ := by linarith
  have t0 : 0 ≤ 13.9 / σ - delta := by rw [sub_nonneg, le_div_iff₀ σ0]; nlinarith [delta_mem.2, delta_pos]
  refine (mul_le_mul_right ((hp g hg).trans (rounded_le μ (var b) (least b M) n (s := 5.6 / σ) (by positivity) t0 hg hK)) _).trans ?_
  rw [mul_add, mul_add, act_add, act_monomial, act_poly, Finset.mul_sum, mul_left_comm _ K, mul_comm (2⁻¹ ^ 136)]
  refine add_le_add (add_le_add ?_ (Finset.sum_le_sum fun j hj => ?_)) (mul_le_mul_right (mul_le_mul_right (ofReal_exp_le ?_) _) _)
  · rw [← mul_assoc, Nat.cast_zero, add_zero]
    refine mul_le_mul_left ((mul_le_mul_right (ofReal_exp_le (k := 20) ?_) _).trans (le_of_eq ?_)) _
    · have : 5.6 / σ * (5.6 * σ) ≤ 5.6 / σ * (μ - least b M) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      rw [show 5.6 / σ * (5.6 * σ) = 5.6 ^ 2 by field_simp] at this
      rw [v, show σ ^ 2 * (-(5.6 / σ)) ^ 2 = 5.6 ^ 2 by field_simp]
      push_cast; linarith
    · rw [show (2 : ℝ≥0∞) ^ 128 = 2 ^ 108 * 2 ^ 20 by norm_num, mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel (by simp) (by simp)]
      norm_num
  · have j1 : (j : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.1 hj
    have j0 : (0 : ℝ) ≤ j := j.cast_nonneg
    rw [← mul_assoc]
    refine mul_le_mul_left ((mul_le_mul_right (normal_cell (by rw [v]; positivity) ?_) _).trans ?_) _
    · rw [v, div_pow, div_le_one (by positivity)]
      push_cast
      exact sq_le_sq' (by nlinarith) (by nlinarith)
    · rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow zero_le_two, ← ENNReal.ofReal_mul (by positivity), mul_comm,
        ← ENNReal.ofReal_natCast, honest, force_eq]
      refine ENNReal.ofReal_le_ofReal (normal_le (by omega) ?_)
      rw [Nat.cast_natAbs, Int.cast_abs, sq_abs, hμ]
      push_cast
      ring
  · have : 13.9 / σ * (13.9 * σ) ≤ 13.9 / σ * (least b M + n - 1 - μ) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [show 13.9 / σ * (13.9 * σ) = 13.9 ^ 2 by field_simp] at this
    rw [v, add_sub_cancel, show σ ^ 2 * (13.9 / σ) ^ 2 = 13.9 ^ 2 by field_simp]
    have : delta * (least b M + n) ≤ 0.0027077 * 686 := by nlinarith [delta_mem.2, delta_pos]
    push_cast; linarith

end Pingo.Bound.Size
