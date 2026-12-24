import LowerBounds.Trapdoor.Proof.Mean
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
/-! # Fano's inequality by exponential moments

Independent signatures, each with min-entropy `κ i`, go into one prover with `M` possible outputs, and a decoder for each
signer guesses that signer's signature from the output. If the decoders hit with chances `h i`, then
`∑ i, a i · h i ≤ log M - u log α`, where `a i = log (2^(κ i) (1 - α) / α)`, for any `α` in `(0, 1/2]`.

The proof bounds the mean of `exp (∑ i, a i · hit i)` by `M / α^u` and then takes logarithms. By convexity each factor
`exp (a i · hit i)` is at most `1 + hit i · (e^(a i) - 1)`. Summing over the `M` outputs in place of drawing one, the
signatures become independent of the output, so the mean of the product is a product of means, and each mean is at
most `1 / α` because no signature has probability over `2^-κ`. No entropy and no bound on the number of signatures is
needed. -/
noncomputable section
namespace LowerBounds.Trapdoor
open Classical Function Common
open scoped ENNReal

variable {V Sg Y : Type} {u : ℕ}

/-- The chance that the decoder's guess from the output `y` equals the signature `o` (zero if there is none). -/
def hitAt (d : Y → PMF Sg) (o : Option Sg) (y : Y) : ℝ≥0∞ := match o with | some g => d y g | none => 0

theorem hitAt_le_one (d : Y → PMF Sg) (o : Option Sg) (y : Y) : hitAt d o y ≤ 1 := by
  cases o with
  | none => simp [hitAt]
  | some g => exact PMF.coe_le_one _ _

theorem tsum_hitAt (d : Y → PMF Sg) (y : Y) : ∑' o, hitAt d o y = 1 := by
  rw [← (Option.some_injective Sg).tsum_eq (f := fun o => hitAt d o y)]
  · exact PMF.tsum_coe _
  · intro o ho; cases o with
    | none => simp [hitAt] at ho
    | some g => exact ⟨g, rfl⟩

/-- Convexity of the exponential, in the form used here. -/
theorem exp_mul_le (a h : ℝ) (h0 : 0 ≤ h) (h1 : h ≤ 1) : Real.exp (a * h) ≤ 1 + h * (Real.exp a - 1) := by
  have := convexOn_exp.2 (Set.mem_univ a) (Set.mem_univ 0) h0 (by linarith : 0 ≤ 1 - h) (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at this
  rw [mul_comm a h]; linarith

/-- A guess hits a signature with chance at most the largest mass of a signature. -/
theorem ex_hitAt (p : PMF (Option Sg)) (d : Y → PMF Sg) (y : Y) {c : ℝ≥0∞} (hp : ∀ s, p (some s) ≤ c) :
    (ex p fun o => hitAt d o y) ≤ c := by
  have hpt : ∀ o, p o * hitAt d o y ≤ c * hitAt d o y := by
    intro o; cases o with
    | none => simp only [hitAt, mul_zero, le_refl]
    | some g => gcongr; exact hp g
  calc ∑' o, p o * hitAt d o y ≤ ∑' o, c * hitAt d o y := ENNReal.tsum_le_tsum hpt
    _ = c := by rw [ENNReal.tsum_mul_left, tsum_hitAt, mul_one]

/-- The mean of a signer's factor is at most `1 / α`. -/
theorem ex_factor (p : PMF (Option Sg)) (H : Option Sg → ℝ≥0∞) (κ α : ℝ) (hα : 0 < α) (hα1 : α < 1)
    (hp : ex p H ≤ ENNReal.ofReal (2 ^ (-κ))) :
    ex p (fun o => 1 + H o * ENNReal.ofReal (2 ^ κ * (1 - α) / α - 1)) ≤ ENNReal.ofReal (1 / α) := by
  rw [ex_add, ex_const]
  have h1 : ex p (fun o => H o * ENNReal.ofReal (2 ^ κ * (1 - α) / α - 1)) ≤
      ENNReal.ofReal (2 ^ (-κ)) * ENNReal.ofReal (2 ^ κ * (1 - α) / α - 1) := by
    have e : (fun o => H o * ENNReal.ofReal (2 ^ κ * (1 - α) / α - 1)) =
        fun o => ENNReal.ofReal (2 ^ κ * (1 - α) / α - 1) * H o := funext fun o => mul_comm _ _
    rw [e, ex_mul_left, mul_comm]
    exact mul_le_mul' hp le_rfl
  refine (add_le_add le_rfl h1).trans ?_
  have hk : (0 : ℝ) < 2 ^ (-κ) := by positivity
  have hk' : (2 : ℝ) ^ (-κ) * 2 ^ κ = 1 := by rw [← Real.rpow_add (by norm_num)]; simp
  rw [← ENNReal.ofReal_mul hk.le, ← ENNReal.ofReal_one]
  have e1 : 2 ^ (-κ) * (2 ^ κ * (1 - α) / α - 1) = (1 - α) / α - 2 ^ (-κ) := by
    have : 2 ^ (-κ) * (2 ^ κ * (1 - α) / α) = (2 ^ (-κ) * 2 ^ κ) * ((1 - α) / α) := by ring
    rw [mul_sub, this, hk']; ring
  have e2 : 1 + (1 - α) / α = 1 / α := by field_simp; ring
  rcases le_or_gt 0 (2 ^ (-κ) * (2 ^ κ * (1 - α) / α - 1)) with hx | hx
  · rw [← ENNReal.ofReal_add zero_le_one hx]; apply ENNReal.ofReal_le_ofReal; rw [e1]; linarith
  · rw [ENNReal.ofReal_of_nonpos hx.le, add_zero]; apply ENNReal.ofReal_le_ofReal
    rw [le_div_iff₀ hα]; linarith

section Moment

/-- The prover's output is as narrow as one of `M` values: a mean over it is at most `M` times a bound on the means at
fixed outputs. -/
def Narrow {Z : Type} (p : PMF Z) (prove : Z → PMF Y) (M : ℕ) : Prop :=
  ∀ (G : Z → Y → ℝ≥0∞) (c : ℝ≥0∞), (∀ y, (ex p fun z => G z y) ≤ c) → (ex p fun z => ex (prove z) (G z)) ≤ M * c
theorem narrow_card {Z : Type} [Fintype Y] (p : PMF Z) (prove : Z → PMF Y) : Narrow p prove (Fintype.card Y) := by
  intro G c h
  have h1 : ∀ z, ex (prove z) (G z) ≤ ∑ y, G z y := fun z => by
    simp only [ex]; rw [tsum_fintype]
    exact Finset.sum_le_sum fun y _ => mul_le_of_le_one_left' (PMF.coe_le_one _ _)
  calc _ ≤ ex p (fun z => ∑ y, G z y) := ex_mono _ h1
    _ = ∑ y, ex p (fun z => G z y) := ex_sum _ _ _
    _ ≤ ∑ _y : Y, c := Finset.sum_le_sum fun y _ => h y
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- For one view: the mean of the product of the factors is at most `M / α^u`. -/
theorem ex_prod_le (sgn : Fin u → PMF (Option Sg)) (prove : (Fin u → Option Sg) → PMF Y) {M : ℕ}
    (hM : Narrow (each u sgn) prove M) (H : Fin u → Option Sg → Y → ℝ≥0∞) (κ : Fin u → ℝ)
    (hκ : ∀ i y, (ex (sgn i) fun o => H i o y) ≤ ENNReal.ofReal (2 ^ (-κ i))) {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    ex (each u sgn) (fun σ => ex (prove σ) fun y =>
      ∏ i, (1 + H i (σ i) y * ENNReal.ofReal (2 ^ κ i * (1 - α) / α - 1)))
      ≤ M * ENNReal.ofReal (1 / α) ^ u := by
  refine hM _ _ fun y => ?_
  rw [ex_each_prod u sgn fun i o => 1 + H i o y * ENNReal.ofReal (2 ^ κ i * (1 - α) / α - 1)]
  refine (Finset.prod_le_prod' fun i _ => ex_factor _ _ _ _ hα hα1 (hκ i y)).trans (le_of_eq ?_)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The exponential of a weighted sum of hits is at most the product of the factors. -/
theorem exp_sum_le (a : Fin u → ℝ) (ha : ∀ i, 0 ≤ a i) (h : Fin u → ℝ≥0∞) (h1 : ∀ i, h i ≤ 1) :
    ENNReal.ofReal (Real.exp (∑ i, a i * (h i).toReal)) ≤ ∏ i, (1 + h i * ENNReal.ofReal (Real.exp (a i) - 1)) := by
  rw [Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun i _ => (Real.exp_pos _).le]
  refine Finset.prod_le_prod' fun i _ => ?_
  have hne : h i ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (h1 i)
  have hr : (h i).toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (h1 i)
  have he : 0 ≤ Real.exp (a i) - 1 := by linarith [Real.one_le_exp (ha i)]
  calc ENNReal.ofReal (Real.exp (a i * (h i).toReal)) ≤ ENNReal.ofReal (1 + (h i).toReal * (Real.exp (a i) - 1)) :=
        ENNReal.ofReal_le_ofReal (exp_mul_le _ _ ENNReal.toReal_nonneg hr)
    _ = 1 + h i * ENNReal.ofReal (Real.exp (a i) - 1) := by
        rw [ENNReal.ofReal_add zero_le_one (mul_nonneg ENNReal.toReal_nonneg he), ENNReal.ofReal_one,
          ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hne]

/-- Jensen's step, pointwise. -/
theorem ofReal_add_one_le (x c : ℝ) (hx : 0 ≤ x) (hc : 0 ≤ c) :
    ENNReal.ofReal x + 1 ≤ ENNReal.ofReal (Real.exp x) * ENNReal.ofReal (Real.exp (-c)) + ENNReal.ofReal c := by
  rw [← ENNReal.ofReal_mul (Real.exp_pos x).le, ← Real.exp_add, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_add hx zero_le_one, ← ENNReal.ofReal_add (Real.exp_pos _).le hc]
  apply ENNReal.ofReal_le_ofReal; linarith [Real.add_one_le_exp (x + -c)]

/-- **Fano's inequality by exponential moments.** `H i v o y` is the chance of a hit on signer `i`'s signature `o` from the
view `v` and the output `y`, by one guess or by a list of guesses. -/
theorem fano (D : PMF V) (sgn : V → Fin u → PMF (Option Sg)) (prove : V → (Fin u → Option Sg) → PMF Y)
    {M : ℕ} (hM1 : 1 ≤ M) (hN : ∀ v, Narrow (each u (sgn v)) (prove v) M)
    (H : Fin u → V → Option Sg → Y → ℝ≥0∞) (hH : ∀ i v o y, H i v o y ≤ 1) (κ : V → Fin u → ℝ) (hκ0 : ∀ v i, 0 ≤ κ v i)
    (hκ : ∀ v i y, (ex (sgn v i) fun o => H i v o y) ≤ ENNReal.ofReal (2 ^ (-κ v i))) {α : ℝ} (hα : 0 < α) (hα2 : α ≤ 1 / 2) :
    ex D (fun v => ex (each u (sgn v)) fun σ => ex (prove v σ) fun y =>
      ∑ i, ENNReal.ofReal (Real.log (2 ^ κ v i * (1 - α) / α)) * H i v (σ i) y)
    ≤ ENNReal.ofReal (Real.log M - u * Real.log α) := by
  have hα1 : α < 1 := by linarith
  have hM : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  set c := Real.log M - u * Real.log α with hcdef
  have hc : 0 ≤ c := by
    have := Real.log_nonneg hM; have := Real.log_neg hα hα1
    nlinarith [(Nat.cast_nonneg u : (0 : ℝ) ≤ u)]
  -- the weights
  set a : V → Fin u → ℝ := fun v i => Real.log (2 ^ κ v i * (1 - α) / α)
  have hpos : ∀ v i, 0 < 2 ^ κ v i * (1 - α) / α := fun v i => by
    have : (0 : ℝ) < 2 ^ κ v i := by positivity
    exact div_pos (mul_pos this (by linarith)) hα
  have hge : ∀ v i, 1 ≤ 2 ^ κ v i * (1 - α) / α := fun v i => by
    rw [le_div_iff₀ hα]
    have : (1 : ℝ) ≤ 2 ^ κ v i := Real.one_le_rpow (by norm_num) (hκ0 v i)
    nlinarith
  have ha : ∀ v i, 0 ≤ a v i := fun v i => Real.log_nonneg (hge v i)
  have hea : ∀ v i, Real.exp (a v i) = 2 ^ κ v i * (1 - α) / α := fun v i => Real.exp_log (hpos v i)
  -- pointwise
  set X : V → (Fin u → Option Sg) → Y → ℝ := fun v σ y => ∑ i, a v i * (H i v (σ i) y).toReal
  have hX0 : ∀ v σ y, 0 ≤ X v σ y := fun v σ y =>
    Finset.sum_nonneg fun i _ => mul_nonneg (ha v i) ENNReal.toReal_nonneg
  have hXE : ∀ v σ y, (∑ i, ENNReal.ofReal (a v i) * H i v (σ i) y) = ENNReal.ofReal (X v σ y) := by
    intro v σ y
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (ha v i) ENNReal.toReal_nonneg]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_mul (ha v i), ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hH _ _ _ _))]
  have hpt : ∀ v σ y, ENNReal.ofReal (X v σ y) + 1 ≤
      (∏ i, (1 + H i v (σ i) y * ENNReal.ofReal (2 ^ κ v i * (1 - α) / α - 1))) *
        ENNReal.ofReal (Real.exp (-c)) + ENNReal.ofReal c := by
    intro v σ y
    refine (ofReal_add_one_le _ c (hX0 v σ y) hc).trans ?_
    gcongr
    have := exp_sum_le (a v) (ha v) (fun i => H i v (σ i) y) (fun i => hH _ _ _ _)
    simpa only [hea] using this
  -- the mean
  have hmean : ex D (fun v => ex (each u (sgn v)) fun σ => ex (prove v σ) fun y => ENNReal.ofReal (X v σ y)) + 1 ≤
      1 + ENNReal.ofReal c := by
    have step : ex D (fun v => ex (each u (sgn v)) fun σ => ex (prove v σ) fun y => ENNReal.ofReal (X v σ y) + 1) ≤
        ex D (fun v => ex (each u (sgn v)) fun σ => ex (prove v σ) fun y =>
          (∏ i, (1 + H i v (σ i) y * ENNReal.ofReal (2 ^ κ v i * (1 - α) / α - 1))) *
            ENNReal.ofReal (Real.exp (-c)) + ENNReal.ofReal c) :=
      ex_mono _ fun v => ex_mono _ fun σ => ex_mono _ fun y => hpt v σ y
    simp only [ex_add, ex_const] at step
    refine step.trans ?_
    simp only [mul_comm _ (ENNReal.ofReal (Real.exp (-c))), ex_mul_left]
    gcongr
    calc ENNReal.ofReal (Real.exp (-c)) * ex D (fun v => ex (each u (sgn v)) fun σ => ex (prove v σ) fun y =>
          ∏ i, (1 + H i v (σ i) y * ENNReal.ofReal (2 ^ κ v i * (1 - α) / α - 1)))
        ≤ ENNReal.ofReal (Real.exp (-c)) * ex D (fun _ => M * ENNReal.ofReal (1 / α) ^ u) := by
          gcongr; exact ex_mono _ fun v => ex_prod_le _ _ (hN v) (fun i => H i v) _ (hκ v) hα hα1
      _ = 1 := by
          rw [ex_const, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
          rw [← ENNReal.ofReal_one]; congr 1
          have hpow : Real.exp (u * Real.log α) = α ^ u := by rw [← Real.log_pow, Real.exp_log (pow_pos hα u)]
          have hM0 : (0 : ℝ) < M := by linarith
          rw [hcdef, Real.exp_neg, Real.exp_sub, Real.exp_log hM0, hpow]
          field_simp
          rw [← mul_pow, mul_one_div_cancel hα.ne', one_pow]
  have : ex D (fun v => ex (each u (sgn v)) fun σ => ex (prove v σ) fun y => ENNReal.ofReal (X v σ y)) ≤
      ENNReal.ofReal c := by
    rw [add_comm (1 : ℝ≥0∞)] at hmean
    exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).1 hmean
  refine le_of_eq_of_le ?_ this
  congr 1; funext v; congr 1; funext σ; congr 1; funext y; exact hXE v σ y
end Moment

end LowerBounds.Trapdoor
