import Ml87.Glaze.Centred.Game.Proof.Figures.Covered
import Ml87.Glaze.Centred.Game.Proof.Figures.Sphere
import Ml87.Glaze.Centred.Game.Proof.Figures.Pieces
import Ml87.Glaze.Centred.Game.Proof.Figures.Derived
-- A copy of `Glaze.Centred.Game.Proof.Figures.Series` at the constants of ML-DSA-87.
/-! # The transform of `Y(u)` as a power series -/
noncomputable section
namespace Glaze.Game.Qty
open MeasureTheory ProbabilityTheory Real Finset Glaze.Proof.Table Pingo.Scores.Proof

/-- The sum of `k`-th powers over the shells, with the weights 32 and 1. -/
def powers (l : List ℕ) (k : ℕ) : ℕ := (l.take 31).foldr (fun x s => 32 * x ^ k + s) ((l.drop 31).foldr (fun x s => x ^ k + s) 0)
/-- `1024^(k+1)` times the mean of `hi^k + (-lo)^k` over the shells. -/
def shellSum (k : ℕ) : ℕ := if k % 2 = 0 then powers highTable k + powers lowTable k else powers highTable k - powers lowTable k
/-- The coefficient of `z^k` in the transform of `Y(u)`, on the scale `3⁵⁵⁵` and rounded down. -/
def coef (k : ℕ) : ℕ := (halfMoment k).num.toNat * shellSum k * 3 ^ 555 / ((halfMoment k).den * 1024 ^ (k + 1) * k.factorial)
/-- The coefficients, each times `243^(319 - k)`, from `k = 319` down. -/
def coefs : List ℕ := (List.range 320).reverse.map fun k => coef k * 243 ^ (319 - k)
theorem coefs_eq : coefs = scaled := by decide +kernel
/-- The check of one row. -/
def rowCheck (ρ : Row) (a : ℕ) (E : ℚ) : Bool :=
  rowWith ρ a E coefs ((List.range 244).map fun j => sizeUp coefs a (4 * j)) (List.range' ρ.fewest (ρ.m + 1 - ρ.fewest))
theorem rowCheck_of {ρ : Row} {a : ℕ} {E : ℚ} {sizes : List ℕ} (e : Sizes a sizes)
    (h : rowWith ρ a E scaled sizes (List.range' ρ.fewest (ρ.m + 1 - ρ.fewest)) = true) : rowCheck ρ a E = true := by
  rw [rowCheck, coefs_eq, e, h]

theorem le_ru (q : ℚ) : q ≤ ru q := by
  rw [ru, Rat.mkRat_eq_div, le_div_iff₀ (by positivity), Nat.cast_pow, Nat.cast_ofNat]; exact Int.le_ceil _
theorem le_ru' {x : ℝ} {q : ℚ} (h : x ≤ q) : x ≤ ru q := h.trans (Rat.cast_le.2 (le_ru q))
theorem le_expUp {x : ℚ} (h : x ≤ 4096) : exp x ≤ expUp x := by
  refine le_ru' ?_
  split_ifs with c
  · exact le_expHi c h
  · have p : 0 ≤ -x := by linarith
    have l := expLo_le p
    have z : (0 : ℚ) < expLo (-x) := by
      have s : 1 ≤ series (-x / 4096) := by
        rw [series, sum_range_succ']
        simpa using sum_nonneg fun i _ => by positivity
      have : (1 : ℤ) ≤ ⌊series (-x / 4096) * 2 ^ 64⌋ := Int.le_floor.2 (by push_cast; nlinarith)
      have : (1 : ℚ) ≤ ⌊series (-x / 4096) * 2 ^ 64⌋ := by exact_mod_cast this
      rw [expLo]; positivity
    rw [Rat.cast_inv, ← inv_inv (exp x), ← exp_neg]
    exact inv_anti₀ (Rat.cast_pos.2 z) (by simpa using l)

/-! ## Moments -/
theorem hi_le {s : ℕ} (hs : s < 63) : 0 ≤ lo s ∧ lo s ≤ hi s ∧ hi s ≤ 23.6 := by
  obtain ⟨a, b⟩ := (by decide +kernel : ∀ s < 63, lowTable.getD s 0 ≤ highTable.getD s 0 ∧ highTable.getD s 0 ≤ 24163) s hs
  have a : (lowTable.getD s 0 : ℝ) ≤ highTable.getD s 0 := by exact_mod_cast a
  have b : (highTable.getD s 0 : ℝ) ≤ 24163 := by exact_mod_cast b
  unfold lo hi
  exact ⟨by positivity, by linarith, by linarith⟩
theorem measurable_excess : Measurable fun p : ℝ × (ZMod 32 × ZMod 32) => excess (lo (shell p.2.1 p.2.2)) (hi (shell p.2.1 p.2.2)) p.1 := by
  unfold excess
  exact (((measurable_of_finite fun j : ZMod 32 × ZMod 32 => hi (shell j.1 j.2)).comp measurable_snd).mul (by fun_prop)).sub
    (((measurable_of_finite fun j : ZMod 32 × ZMod 32 => lo (shell j.1 j.2)).comp measurable_snd).mul (by fun_prop))
theorem excess_bound : ∀ᵐ p ∂(projLaw 256 1).prod (Glaze.unif (ZMod 32 × ZMod 32)),
    |excess (lo (shell p.2.1 p.2.2)) (hi (shell p.2.1 p.2.2)) p.1| ≤ 23.6 := by
  have := unif_prob (ZMod 32 × ZMod 32)
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (projLaw_ae_bound 256 1 zero_le_one)] with p hp
  obtain ⟨a, b, c⟩ := hi_le (shell_lt p.2.1 p.2.2)
  exact (abs_excess_le a b).trans (by nlinarith [abs_nonneg p.1])
theorem bare_bound : ∀ᵐ y ∂bare, |y| ≤ 23.6 := by
  rw [bare, excessLaw, ae_map_iff measurable_excess.aemeasurable (measurableSet_le (by fun_prop) measurable_const)]
  exact excess_bound
theorem integrable_bare {E : Type} [NormedAddCommGroup E] {f : ℝ → E} (hf : Continuous f) : Integrable f bare := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-23.6 : ℝ)) (b := 23.6)).exists_bound_of_continuousOn hf.continuousOn
  exact .of_bound hf.aestronglyMeasurable M (bare_bound.mono fun y hy => hM _ (abs_le.1 hy))

theorem excess_moment (l h : ℝ) (k : ℕ) : ∫ u, excess l h u ^ k ∂projLaw 256 1 = (h ^ k + (-l) ^ k) * halfMoment k := by
  have := projLaw_prob 256 1
  have : NullSingletonClass (projLaw 256 1) := ⟨fun x => by
    rw [projLaw_eq]; exact withDensity_absolutelyContinuous _ _ (measure_singleton x)⟩
  have i : Integrable (fun u => excess l h u ^ k) (projLaw 256 1) :=
    integrable_comp_bdd (f := fun u => excess l h u ^ k) (excess_continuous.pow k) measurable_id (projLaw_ae_bound 256 1 zero_le_one)
  have up : ∫ u in Set.Ioi 0, excess l h u ^ k ∂projLaw 256 1 = h ^ k * halfMoment k := by
    rw [← halfMoments k, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun u hu => by simp only [excess_pos (le_of_lt hu), mul_pow]
  have down : ∫ u in Set.Iic 0, excess l h u ^ k ∂projLaw 256 1 = (-l) ^ k * halfMoment k := by
    conv_lhs => rw [← projLaw_neg 256 1]
    rw [setIntegral_map (f := fun u => excess l h u ^ k) (g := fun ξ : ℝ => -ξ) measurableSet_Iic
      (excess_continuous.pow k).aestronglyMeasurable (by fun_prop),
      show (fun ξ : ℝ => -ξ) ⁻¹' Set.Iic 0 = Set.Ici 0 by ext; simp, integral_Ici_eq_integral_Ioi, ← halfMoments k, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun u hu => by simp only [excess_neg (le_of_lt hu), ← neg_mul, mul_pow]
  rw [← integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) i, Set.compl_Ioi, up, down]; ring

theorem foldr_pow (c k z : ℕ) (l : List ℕ) : l.foldr (fun x s => c * x ^ k + s) z = ∑ i ∈ range l.length, c * l.getD i 0 ^ k + z := by
  induction l with
  | nil => simp
  | cons x l ih => rw [List.foldr_cons, ih, List.length_cons, sum_range_succ']; simp; ring
theorem powers_eq {l : List ℕ} (hl : l.length = 63) (k : ℕ) :
    powers l k = ∑ s ∈ range 63, (if s < 31 then 32 else 1) * l.getD s 0 ^ k := by
  have := foldr_pow 1 k 0 (l.drop 31)
  simp only [one_mul] at this
  rw [powers, foldr_pow, this, List.length_take, List.length_drop, hl, show min 31 63 = 31 from rfl, show 63 - 31 = 32 from rfl,
    add_zero, show range 63 = range (31 + 32) from rfl, sum_range_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact sum_congr rfl fun s hs => by
      rw [if_pos (mem_range.1 hs), List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (mem_range.1 hs)]
  · exact sum_congr rfl fun s _ => by
      rw [if_neg (by omega), one_mul, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]
theorem shellSum_eq (k : ℕ) :
    (shellSum k : ℝ) = ∑ s ∈ range 63, (if s < 31 then 32 else 1 : ℕ) * ((highTable.getD s 0 : ℝ) ^ k + (-(lowTable.getD s 0 : ℝ)) ^ k) := by
  have a := powers_eq (l := highTable) rfl k
  have b := powers_eq (l := lowTable) rfl k
  have c : powers lowTable k ≤ powers highTable k := by
    rw [a, b]
    exact sum_le_sum fun s hs => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      ((by decide +kernel : ∀ s < 63, lowTable.getD s 0 ≤ highTable.getD s 0) s (mem_range.1 hs)) _)
  rw [shellSum]
  split_ifs with h
  · rw [Nat.cast_add, a, b]; push_cast
    simp only [(Nat.even_iff.2 h).neg_pow, mul_add, sum_add_distrib]
  · rw [Nat.cast_sub c, a, b]; push_cast
    simp only [(Nat.odd_iff.2 (by omega : k % 2 = 1)).neg_pow, mul_add, mul_neg, sum_add_distrib, sum_neg_distrib, sub_eq_add_neg]
theorem bare_moment (k : ℕ) : ∫ y, y ^ k ∂bare = halfMoment k * shellSum k / 1024 ^ (k + 1) := by
  have := unif_prob (ZMod 32 × ZMod 32)
  have := projLaw_prob 256 1
  rw [bare, excessLaw, integral_map measurable_excess.aemeasurable (by fun_prop),
    integral_prod_symm _ (integrable_comp_bdd (f := fun y => y ^ k) (by fun_prop) measurable_excess excess_bound)]
  simp only [excess_moment]
  rw [Glaze.unif, integral_smul_measure, integral_count,
    Prem.sum_shell fun s => (hi s ^ k + (-lo s) ^ k) * (halfMoment k : ℝ), shellSum_eq, mul_sum, sum_div, smul_sum]
  refine sum_congr rfl fun s _ => ?_
  simp only [hi, lo, ← neg_div, div_pow, Fintype.card_prod, ZMod.card, smul_eq_mul, nsmul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  push_cast; field_simp; ring

/-! ## The series -/
theorem halfMoment_pos : ∀ k, 0 < halfMoment k
  | 0 => by norm_num [halfMoment]
  | 1 => by have := Nat.doubleFactorial_pos 255; unfold halfMoment; positivity
  | k + 2 => by have := halfMoment_pos k; unfold halfMoment; positivity
theorem div_mem (u v : ℕ) : ((u / v : ℕ) : ℝ) ≤ u / v ∧ (u / v : ℝ) ≤ (u / v : ℕ) + 1 :=
  ⟨Nat.cast_div_le, by rw [← Nat.floor_div_eq_div (K := ℝ)]; exact (Nat.lt_floor_add_one _).le⟩
theorem cast_le' {p q : ℚ} {x y : ℝ} (h : p ≤ q) (hx : x = p) (hy : y = q) : x ≤ y := by rw [hx, hy]; exact Rat.cast_le.2 h
theorem coef_near (k : ℕ) : |(∫ y, y ^ k ∂bare) / k.factorial * 3 ^ 555 - coef k| ≤ 1 := by
  have p := halfMoment_pos k
  have n : ((halfMoment k).num.toNat : ℝ) = (halfMoment k).num := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.2 p.le)
  have e : (∫ y, y ^ k ∂bare) / k.factorial * 3 ^ 555 = (((halfMoment k).num.toNat * shellSum k * 3 ^ 555 : ℕ) : ℝ) /
      (((halfMoment k).den * 1024 ^ (k + 1) * k.factorial : ℕ) : ℝ) := by
    rw [bare_moment, Rat.cast_def]; push_cast; rw [n]; field_simp
  rw [e, coef, abs_le]
  have := div_mem ((halfMoment k).num.toNat * shellSum k * 3 ^ 555) ((halfMoment k).den * 1024 ^ (k + 1) * k.factorial)
  generalize (halfMoment k).num.toNat * shellSum k * 3 ^ 555 = u at *
  generalize (halfMoment k).den * 1024 ^ (k + 1) * k.factorial = v at *
  constructor <;> linarith [this.1, this.2]
theorem exp_rest {r : ℝ} (h : 0 ≤ r) (n : ℕ) : exp r - ∑ m ∈ range n, r ^ m / m.factorial ≤ r ^ n / n.factorial * exp r := by
  have s : HasSum (fun m => r ^ m / m.factorial) (exp r) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp r
  refine hasSum_le (fun m => ?_) ((hasSum_nat_add_iff' n).2 s) (s.mul_left _)
  rw [div_mul_div_comm, ← pow_add, add_comm m n]
  gcongr
  exact_mod_cast Nat.le_of_dvd (n + m).factorial_pos (Nat.factorial_mul_factorial_dvd_factorial_add n m)
theorem series_near {s : ℂ} (h : ‖s‖ ≤ 5.4) :
    ‖bareTransform s - ∑ k ∈ range 320, s ^ k * ((∫ y, y ^ k ∂bare) / k.factorial : ℝ)‖ ≤ 1 / (2 * 3 ^ 40) := by
  have e : ∑ k ∈ range 320, s ^ k * ((∫ y, y ^ k ∂bare) / k.factorial : ℝ) = ∫ y : ℝ, ∑ k ∈ range 320, (s * y) ^ k / k.factorial ∂bare := by
    rw [integral_finsetSum _ fun k _ => integrable_bare (by fun_prop)]
    refine sum_congr rfl fun k _ => ?_
    rw [← integral_div, ← integral_complex_ofReal, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun y => by simp [mul_pow, mul_div_assoc])
  rw [e, bareTransform, ← integral_sub (integrable_bare (by fun_prop)) (integrable_bare (by fun_prop))]
  refine (norm_integral_le_of_norm_le (g := fun y => 5.4 ^ 320 / (Nat.factorial 320) * 2.72 ^ 128 * y ^ 320)
    (integrable_bare (by fun_prop)) (bare_bound.mono fun y hy => ?_)).trans ?_
  · refine (Complex.norm_exp_sub_sum_le_exp_norm_sub_sum _ _).trans ((exp_rest (norm_nonneg _) _).trans ?_)
    have a : ‖s * y‖ ≤ 5.4 * |y| := by rw [norm_mul, Complex.norm_real]; gcongr; exact le_rfl
    have b : exp ‖s * y‖ ≤ 2.72 ^ 128 := (exp_le_exp.2 (a.trans (by push_cast; linarith))).trans (Prem.exp_nat_le 128)
    calc _ ≤ (5.4 * |y|) ^ 320 / (Nat.factorial 320) * 2.72 ^ 128 := mul_le_mul (div_le_div_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) a _) (Nat.cast_nonneg _)) b (exp_pos _).le
          (div_nonneg (pow_nonneg ((norm_nonneg _).trans a) _) (Nat.cast_nonneg _))
      _ = _ := by rw [mul_pow, Even.pow_abs ⟨160, rfl⟩, mul_div_right_comm, mul_right_comm]
  · rw [integral_const_mul, bare_moment]
    have : (5.4 : ℚ) ^ 320 / (Nat.factorial 320) * 2.72 ^ 128 * (halfMoment 320 * shellSum 320 / 1024 ^ (320 + 1)) ≤ 1 / (2 * 3 ^ 40) := by
      decide +kernel
    exact cast_le' this (by simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofScientific, Rat.cast_natCast, Rat.cast_ofNat])
      (by simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat])

/-- The complex number that four parts stand for. -/
def parts4 (r : ℕ × ℕ × ℕ × ℕ) : ℂ := (r.1 - r.2.1 : ℝ) + (r.2.2.1 - r.2.2.2 : ℝ) * Complex.I
theorem horner_eq (a b : ℕ) (l : List ℕ) : ∀ x x' y y', parts4 (horner a b l x x' y y') =
    l.foldl (fun z (c : ℕ) => z * (a + b * Complex.I) + c) (parts4 (x, x', y, y')) := by
  induction l with
  | nil => intro _ _ _ _; rfl
  | cons c l ih =>
    intro x x' y y'
    simp only [horner, forceN_eq, ih, List.foldl_cons]
    congr 1
    simp only [parts4]; push_cast
    linear_combination (y' - y) * b * Complex.I_sq
theorem foldl_range (s : ℂ) (g : ℕ → ℕ) (n : ℕ) : ∀ z, ((List.range n).reverse.map g).foldl (fun z (c : ℕ) => z * s + c) z =
    z * s ^ n + ∑ k ∈ range n, g k * s ^ k := by
  induction n with
  | zero => simp
  | succ n ih => intro z; rw [List.range_succ, List.reverse_append]; simp only [List.reverse_singleton, List.singleton_append,
      List.map_cons, List.foldl_cons, ih, sum_range_succ]; ring
theorem value_near {a b : ℕ} (h : a ^ 2 + b ^ 2 ≤ 1312 ^ 2) :
    ‖bareTransform ((a + b * Complex.I) / 243) - parts4 (horner a b coefs 0 0 0 0) / 3 ^ 2150‖ ≤ 1 / 3 ^ 40 := by
  set s : ℂ := (a + b * Complex.I) / 243 with hs
  have n : ‖s‖ ≤ 5.4 := by
    rw [hs, norm_div, div_le_iff₀ (by simp), show (a + b * Complex.I : ℂ) = (a : ℝ) + (b : ℝ) * Complex.I by simp,
      Complex.norm_add_mul_I]
    have : (a : ℝ) ^ 2 + b ^ 2 ≤ 1312 ^ 2 := by exact_mod_cast h
    exact sqrt_le_iff.2 ⟨by positivity, this.trans (by norm_num)⟩
  have e : parts4 (horner a b coefs 0 0 0 0) / 3 ^ 2150 = ∑ k ∈ range 320, s ^ k * (coef k / 3 ^ 555 : ℝ) := by
    rw [horner_eq, coefs, foldl_range, show parts4 (0, 0, 0, 0) = 0 by simp [parts4], zero_mul, zero_add, sum_div]
    refine sum_congr rfl fun k hk => ?_
    have p : (3 : ℂ) ^ 2150 = 3 ^ 555 * (243 ^ (319 - k) * 243 ^ k) := by
      rw [← pow_add, Nat.sub_add_cancel (by have := mem_range.1 hk; omega), show (243 : ℂ) = 3 ^ 5 by norm_num, ← pow_mul, ← pow_add]
    rw [p, hs, div_pow]; push_cast; field_simp
  have d : ‖∑ k ∈ range 320, s ^ k * ((∫ y, y ^ k ∂bare) / k.factorial : ℝ) - ∑ k ∈ range 320, s ^ k * (coef k / 3 ^ 555 : ℝ)‖ ≤
      1 / (2 * 3 ^ 40) := by
    rw [← sum_sub_distrib]
    refine (norm_sum_le_of_le (n := fun _ => 5.4 ^ 320 / 3 ^ 555) _ fun k hk => ?_).trans ?_
    · rw [← mul_sub, norm_mul, norm_pow, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        show (∫ y, y ^ k ∂bare) / k.factorial - coef k / 3 ^ 555 = ((∫ y, y ^ k ∂bare) / k.factorial * 3 ^ 555 - coef k) / 3 ^ 555 by
          field_simp, abs_div, abs_of_pos (a := (3 : ℝ) ^ 555) (by positivity), ← mul_div_assoc]
      gcongr
      calc _ ≤ (5.4 : ℝ) ^ k * 1 := by gcongr; exact coef_near k
        _ ≤ _ := by rw [mul_one]; exact pow_le_pow_right₀ (by norm_num) (mem_range.1 hk).le
    · have : (320 : ℚ) * (5.4 ^ 320 / 3 ^ 555) ≤ 1 / (2 * 3 ^ 40) := by decide +kernel
      rw [sum_const, card_range, nsmul_eq_mul]
      exact cast_le' this (by simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofScientific, Nat.cast_ofNat, Rat.cast_ofNat])
        (by simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat])
  rw [e]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans ((add_le_add (series_near n) d).trans_eq (by ring))

theorem le_rootUp (n : ℕ) : √n ≤ rootUp n := by
  rw [rootUp, forceN_eq]
  split_ifs with c
  · exact sqrt_le_iff.2 ⟨by positivity, by rw [sq]; exact_mod_cast c⟩
  · exact sqrt_le_iff.2 ⟨by positivity, by rw [sq]; exact_mod_cast Nat.le_mul_self n⟩
theorem abs_le_div (x x' : ℕ) : |(x - x' : ℝ)| / 3 ^ 2110 ≤ ((x - x' + (x' - x)) / 3 ^ 2110 + 1 : ℕ) := by
  have e : |(x - x' : ℝ)| = ((x - x' + (x' - x) : ℕ) : ℝ) := by
    rcases le_total x x' with c | c
    · rw [Nat.sub_eq_zero_of_le c, zero_add, Nat.cast_sub c, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 c))]
    · rw [Nat.sub_eq_zero_of_le c, add_zero, Nat.cast_sub c, abs_of_nonneg (sub_nonneg.2 (Nat.cast_le.2 c))]
  have := (div_mem (x - x' + (x' - x)) (3 ^ 2110)).2
  rwa [← e, Nat.cast_pow, Nat.cast_ofNat, ← Nat.cast_add_one] at this
theorem sizeUp_spec {a b : ℕ} (h : a ^ 2 + b ^ 2 ≤ 1312 ^ 2) :
    ‖bareTransform ((a + b * Complex.I) / 243)‖ ≤ sizeUp coefs a b / 3 ^ 40 := by
  have v := value_near h
  rw [sizeUp]
  generalize horner a b coefs 0 0 0 0 = r at *
  obtain ⟨x, x', y, y'⟩ := r
  simp only [forceN_eq]
  have p := abs_le_div x x'; have q := abs_le_div y y'
  generalize (x - x' + (x' - x)) / 3 ^ 2110 + 1 = u at *
  generalize (y - y' + (y' - y)) / 3 ^ 2110 + 1 = w at *
  have n : ‖parts4 (x, x', y, y')‖ ≤ 3 ^ 2110 * rootUp (u * u + w * w) := by
    rw [div_le_iff₀ (by positivity)] at p q
    rw [parts4, Complex.norm_add_mul_I]
    refine le_trans (sqrt_le_sqrt (y := (3 ^ 2110) ^ 2 * (u * u + w * w : ℕ)) ?_) ?_
    · have p2 := pow_le_pow_left₀ (abs_nonneg _) p 2; have q2 := pow_le_pow_left₀ (abs_nonneg _) q 2
      rw [sq_abs] at p2 q2
      generalize (3 : ℝ) ^ 2110 = N at *
      push_cast; nlinarith
    · rw [sqrt_mul (by positivity), sqrt_sq (by positivity)]
      exact mul_le_mul_of_nonneg_left (le_rootUp _) (by positivity)
  refine (norm_le_insert' _ (parts4 (x, x', y, y') / 3 ^ 2150)).trans ?_
  rw [norm_div, norm_pow, Complex.norm_ofNat, Nat.cast_add_one, add_div _ (1 : ℝ)]
  refine add_le_add ?_ v
  rw [show (3 : ℝ) ^ 2150 = 3 ^ 2110 * 3 ^ 40 from pow_add 3 2110 40, div_le_div_iff₀ (by positivity) (by positivity), ← mul_assoc,
    mul_comm _ ((3 : ℝ) ^ 2110)]
  exact mul_le_mul_of_nonneg_right n (by positivity)
theorem bareTransform_real (z : ℝ) : bareTransform z = (∫ y, exp (z * y) ∂bare : ℝ) := by
  rw [bareTransform, ← integral_complex_ofReal]; simp
theorem realUp_spec {a : ℕ} (h : a ≤ 1312) : ∫ y, exp (a / 243 * y) ∂bare ≤ realUp coefs a := by
  have := sizeUp_spec (a := a) (b := 0) (by simpa using Nat.pow_le_pow_left h 2)
  rw [show ((a + (0 : ℕ) * Complex.I) / 243 : ℂ) = ((a / 243 : ℝ) : ℂ) by simp, bareTransform_real, Complex.norm_real] at this
  rw [realUp, Rat.mkRat_eq_div]
  exact (le_abs_self _).trans (this.trans_eq (by
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat]))
theorem horner_real (a : ℕ) (l : List ℕ) : ∀ x, (horner a 0 l x 0 0 0).2 = (0, 0, 0) := by
  induction l with
  | nil => intro _; rfl
  | cons c l ih => intro x; simp only [horner, forceN_eq, mul_zero, zero_mul, add_zero, ih]
theorem realDown_spec {a : ℕ} (h : a ≤ 1312) : realDown coefs a ≤ ∫ y, exp (a / 243 * y) ∂bare := by
  have v := value_near (a := a) (b := 0) (by simpa using Nat.pow_le_pow_left h 2)
  rw [show ((a + (0 : ℕ) * Complex.I) / 243 : ℂ) = ((a / 243 : ℝ) : ℂ) by simp, bareTransform_real, parts4, horner_real] at v
  rw [realDown, Rat.mkRat_eq_div]
  generalize (horner a 0 coefs 0 0 0 0).1 = x at *
  have e : (((x : ℝ) - ((0 : ℕ) : ℝ) : ℝ) : ℂ) + (((0 : ℕ) - ((0 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I = ((x : ℝ) : ℂ) := by simp
  rw [e, show ((x : ℝ) : ℂ) / 3 ^ 2150 = ((x / 3 ^ 2150 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] at v
  have f : ((x / 3 ^ 2110 : ℕ) : ℝ) ≤ x / 3 ^ 2110 := by
    have := (div_mem x (3 ^ 2110)).1
    rwa [Nat.cast_pow, Nat.cast_ofNat] at this
  have g : ((x / 3 ^ 2110 : ℕ) : ℝ) / 3 ^ 40 ≤ x / 3 ^ 2150 := by
    rw [show (3 : ℝ) ^ 2150 = 3 ^ 2110 * 3 ^ 40 from pow_add 3 2110 40, ← div_div]; gcongr
  generalize x / 3 ^ 2110 = u at *
  push_cast
  rw [sub_div]
  linarith [(abs_le.1 v).1]

end Glaze.Game.Qty
