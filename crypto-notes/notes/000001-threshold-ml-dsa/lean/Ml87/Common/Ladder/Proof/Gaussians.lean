import Ml87.Common.Ladder.Proof.Deconvolve
import Ml87.Common.Tools.GaussMass
-- A copy of `Common.Ladder.Proof.Gaussians` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # A wide discrete Gaussian is near `five` plus an independent value -/
noncomputable section
namespace Common.Ladder
open Classical Finset Function Real
open scoped ENNReal

theorem measure_add_compl {β : Type} (p : PMF β) (E : Set β) :
    (p.toOuterMeasure E).toReal + (p.toOuterMeasure Eᶜ).toReal = 1 := by
  have e : p.toOuterMeasure E + p.toOuterMeasure Eᶜ = 1 := by
    simp only [PMF.toOuterMeasure_apply, ← ENNReal.tsum_add]
    rw [← p.tsum_coe]; exact tsum_congr fun x => Set.indicator_self_add_compl_apply E p x
  have := congrArg ENNReal.toReal e
  rwa [ENNReal.toReal_add (ne_top_of_le_ne_top ENNReal.one_ne_top (e ▸ le_self_add))
    (ne_top_of_le_ne_top ENNReal.one_ne_top (e ▸ le_add_self))] at this
theorem measure_ne_top' {β : Type} (p : PMF β) (E : Set β) : p.toOuterMeasure E ≠ ⊤ := by
  rw [PMF.toOuterMeasure_apply]
  exact ne_top_of_le_ne_top p.tsum_coe_ne_top (ENNReal.tsum_le_tsum fun x => Set.indicator_le_self E p x)
theorem measure_le_mul {β : Type} {p p' : PMF β} {k k' : ℝ} (hk : 0 ≤ k) (hk' : 0 ≤ k')
    (h : ∀ x, .ofReal k * p x ≤ .ofReal k' * p' x) (E : Set β) :
    k * (p.toOuterMeasure E).toReal ≤ k' * (p'.toOuterMeasure E).toReal := by
  have : .ofReal k * p.toOuterMeasure E ≤ .ofReal k' * p'.toOuterMeasure E := by
    simp only [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun x => ?_
    by_cases hx : x ∈ E
    · simpa [hx] using h x
    · simp [hx]
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top' p' E)) this
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hk, ENNReal.toReal_ofReal hk'] at this
/-- Masses within a factor `1 ± s` give a distance of at most `s/2`. -/
theorem statDist_le_of_ratio {β : Type} {p p' : PMF β} {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1)
    (up : ∀ x, p x ≤ .ofReal (1 + s) * p' x) (lo : ∀ x, .ofReal (1 - s) * p' x ≤ p x) : statDist p p' ≤ s / 2 := by
  refine ciSup_le fun E => ?_
  have u := fun E => measure_le_mul (p := p) (p' := p') (k := 1) (k' := 1 + s) zero_le_one (by linarith) (by simpa using up) E
  have l := fun E => measure_le_mul (p := p') (p' := p) (k' := 1) (k := 1 - s) (by linarith) zero_le_one (by simpa using lo) E
  have a := measure_add_compl p E; have b := measure_add_compl p' E
  have u1 := u E; have u2 := u Eᶜ; have l1 := l E; have l2 := l Eᶜ
  have e : s * (p'.toOuterMeasure E).toReal + s * (p'.toOuterMeasure Eᶜ).toReal = s := by rw [← mul_add, b, mul_one]
  rw [abs_le]; constructor <;> linarith

/-! ## Masses that differ by a factor near 1 -/
/-- The masses as real numbers. -/
def mass (p : PMF ℤ) (x : ℤ) : ℝ := (p x).toReal
theorem mass_nonneg (p : PMF ℤ) (x : ℤ) : 0 ≤ mass p x := ENNReal.toReal_nonneg
theorem ofReal_mass (p : PMF ℤ) (x : ℤ) : .ofReal (mass p x) = p x := ENNReal.ofReal_toReal (p.apply_ne_top x)
theorem hasSum_mass (p : PMF ℤ) : HasSum (mass p) 1 := by
  have := (ENNReal.summable_toReal p.tsum_coe_ne_top).hasSum
  rwa [← ENNReal.tsum_toReal_eq p.apply_ne_top, p.tsum_coe, ENNReal.toReal_one] at this
section Near
variable {p p' : PMF ℤ} {t : ℤ → ℝ} {s : ℝ} (h0 : 0 < s) (h1 : s < 1) (h : ∀ x, |t x - 1| ≤ s)
  (e : ∀ x, p x = .ofReal (t x) * p' x)
include h e
theorem near_le (x : ℤ) : p x ≤ .ofReal (1 + s) * p' x := by
  rw [e x]; gcongr; linarith [(abs_le.1 (h x)).2]
theorem near_ge (x : ℤ) : .ofReal (1 - s) * p' x ≤ p x := by
  rw [e x]; gcongr; linarith [(abs_le.1 (h x)).1]
include h1
theorem near_inv (x : ℤ) : p' x ≤ .ofReal (1 - s)⁻¹ * p x := by
  rw [ENNReal.ofReal_inv_of_pos (by linarith)]
  calc p' x = (ENNReal.ofReal (1 - s))⁻¹ * (.ofReal (1 - s) * p' x) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by simpa using h1) ENNReal.ofReal_ne_top, one_mul]
    _ ≤ _ := by gcongr; exact near_ge h e x
include h0
theorem near_renyi {α : ℝ} (hα : 1 < α) : renyi α p p' ≤ .ofReal (exp (α ^ 2 * s ^ 2 / 2)) := by
  have hp : ∀ x, 0 < t x := fun x => by linarith [(abs_le.1 (h x)).1]
  have em : ∀ x, mass p x = t x * mass p' x := fun x => by
    rw [mass, e x, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hp x).le]; rfl
  set C := cosh (α * s); set S := sinh (α * s)
  have key : ∀ x, t x ^ α ≤ C + (t x - 1) / s * S := fun x => by
    have a : t x ^ α ≤ exp ((t x - 1) / s * (α * s)) := by
      rw [rpow_def_of_pos (hp x)]
      refine exp_le_exp.2 ?_
      rw [show (t x - 1) / s * (α * s) = (t x - 1) * α by field_simp]
      exact mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (hp x)) (by linarith)
    exact a.trans (exp_mul_le_cosh_add_mul_sinh (by rw [abs_div, abs_of_pos h0, div_le_one h0]; exact h x) _)
  let g : ℤ → ℝ := fun x => (C - S / s) * mass p' x + S / s * mass p x
  have gs : HasSum g C := by
    have := ((hasSum_mass p').mul_left (C - S / s)).add ((hasSum_mass p).mul_left (S / s))
    rwa [show (C - S / s) * 1 + S / s * 1 = C by ring] at this
  have ge : ∀ x, t x ^ α * mass p' x ≤ g x := fun x => by
    refine (mul_le_mul_of_nonneg_right (key x) (mass_nonneg _ x)).trans_eq ?_
    simp only [g, em x]; ring
  have g0 : ∀ x, 0 ≤ g x := fun x => (mul_nonneg (rpow_nonneg (hp x).le _) (mass_nonneg _ x)).trans (ge x)
  calc renyi α p p' ≤ ∑' x, ENNReal.ofReal (g x) := by
        refine ENNReal.tsum_le_tsum fun x => le_trans ?_ (ENNReal.ofReal_le_ofReal (ge x))
        rw [ENNReal.ofReal_mul (rpow_nonneg (hp x).le _), ofReal_mass, ← ENNReal.ofReal_rpow_of_pos (hp x),
          e x, ENNReal.mul_rpow_of_nonneg _ _ (by linarith), mul_div_assoc]
        gcongr
        by_cases z : p' x = 0
        · rw [z, ENNReal.zero_rpow_of_pos (by linarith), ENNReal.zero_div]
        · rw [← ENNReal.rpow_sub _ _ z (PMF.apply_ne_top _ _), sub_sub_cancel, ENNReal.rpow_one]
    _ = .ofReal C := by rw [← ENNReal.ofReal_tsum_of_nonneg g0 gs.summable, gs.tsum_eq]
    _ ≤ _ := ENNReal.ofReal_le_ofReal ((cosh_le_exp_half_sq _).trans_eq (by rw [mul_pow]))
end Near

/-! ## The classes of a Gaussian -/
theorem slack_pos (a : ℝ) : 0 < slack a := by unfold slack; positivity
theorem delta_le_two {s : ℝ} (hs : 0 < s) : Gauss.delta s ≤ 2 * exp (-2 * π ^ 2 * s ^ 2) +
    2 * (exp (-2 * π ^ 2 * s ^ 2) ^ 4 * (1 - exp (-2 * π ^ 2 * s ^ 2))⁻¹) := by
  set c := -2 * π ^ 2 * s ^ 2 with hc
  have hc0 : c < 0 := by
    have : 0 < 2 * π ^ 2 * s ^ 2 := by positivity
    linarith
  have hr1 : exp c < 1 := by simpa using exp_lt_exp.2 hc0
  have hg : HasSum (fun j : ℕ => exp c ^ 4 * exp c ^ j) (exp c ^ 4 * (1 - exp c)⁻¹) :=
    (hasSum_geometric_of_lt_one (exp_pos _).le hr1).mul_left _
  have sm := Gauss.summable_delta hs
  unfold Gauss.delta
  rw [sm.tsum_eq_zero_add]
  have := ((summable_nat_add_iff 1).2 sm).tsum_le_tsum (fun j => ?_) hg.summable
  · rw [hg.tsum_eq] at this
    simp only [Nat.cast_zero, zero_add, one_pow, mul_one, ← hc] at this ⊢
    linarith
  · rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]
    refine exp_le_exp.2 ?_
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    rw [← hc]; push_cast
    nlinarith [mul_nonneg this this]
theorem ratio_small {a : ℝ} (ha : 2 ≤ a) : exp (-2 * π ^ 2 * a ^ 2 / 25) ≤ 0.38 := by
  have hp := Gauss.pi_sq_gt
  have ha2 : 4 ≤ a ^ 2 := by nlinarith
  have l := sum_le_exp_of_nonneg (x := 0.9747) (by norm_num) 5
  simp only [sum_range_succ, sum_range_zero, Nat.factorial] at l
  calc _ ≤ exp (-0.9747) := exp_le_exp.2 (by rw [div_le_iff₀ (by norm_num)]; nlinarith)
    _ ≤ _ := by rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]; norm_num at l ⊢; linarith
theorem slack_lt_one {a : ℝ} (ha : 2 ≤ a) : slack a < 1 := by
  have r := ratio_small ha
  have := pow_le_pow_left₀ (exp_pos _).le r 4
  unfold slack; norm_num at this r ⊢; linarith
theorem class_gauss {a : ℝ} (ha : 2 ≤ a) (u : ℝ) (x : ℤ) : |5 * (classMass 5 (gauss a u) x).toReal - 1| ≤ slack a := by
  have h := Gauss.class_near (s := a) (by linarith) u (m := 5) (by norm_num) x
  refine le_trans (by simpa [classMass] using h) ?_
  have r1 := ratio_small ha
  have d1 := delta_le_two (s := a / 5) (by linarith)
  have d2 := Gauss.delta_le_geom (s := a) (by linarith)
  have e : exp (-2 * π ^ 2 * a ^ 2) = exp (-2 * π ^ 2 * a ^ 2 / 25) ^ 25 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  rw [show -2 * π ^ 2 * (a / 5) ^ 2 = -2 * π ^ 2 * a ^ 2 / 25 by ring] at d1
  rw [e] at d2
  unfold slack
  have r0 := exp_pos (-2 * π ^ 2 * a ^ 2 / 25)
  generalize exp (-2 * π ^ 2 * a ^ 2 / 25) = r at *
  have r4 : 0 < r ^ 4 := by positivity
  have r41 : r ^ 4 ≤ 0.021 := (pow_le_pow_left₀ r0.le r1 4).trans (by norm_num)
  have r81 : r ^ 25 ≤ r ^ 4 * 0.01 := by
    rw [show 25 = 4 + 21 from rfl, pow_add]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ r0.le r1 21).trans (by norm_num)) r4.le
  have i1 : (1 - r)⁻¹ ≤ 1.62 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
  have i2 : (1 - r ^ 25)⁻¹ ≤ 1.5 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; norm_num; linarith
  have d1' : Gauss.delta (a / 5) ≤ 2 * r + 3.24 * r ^ 4 := by nlinarith
  have d2' : Gauss.delta a ≤ 0.03 * r ^ 4 := by
    have := mul_le_mul r81 i2 (inv_nonneg.2 (by linarith)) (by positivity)
    linarith
  have d0 := Gauss.delta_nonneg a
  rw [div_le_iff₀ (by linarith)]
  nlinarith
theorem gauss_split {a : ℝ} (ha : a ≠ 0) (u : ℝ) (x : ℤ) :
    gauss a u x = .ofReal (5 * (classMass 5 (gauss a u) x).toReal) * conv five (rest a u) x := by
  have := (deconvolution.1 2 _ ((deconvolution.2 a u ha).2 _) (.inl (deconvolution.2 a u ha).1)).1 x
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal (classMass_ne_top 5 _ x), ENNReal.ofReal_ofNat]
  exact this
theorem gaussians : Gaussians := fun a u ha => by
  have s0 := slack_pos a; have h1 := slack_lt_one ha
  have h := class_gauss ha u
  have e := gauss_split (a := a) (by linarith) u
  exact ⟨near_le h e, near_inv h1 h e, statDist_le_of_ratio s0.le h1.le (near_le h e) (near_ge h e),
    fun α hα => near_renyi s0 h1 h e hα, h1, h⟩
end Common.Ladder
