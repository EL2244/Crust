import Ml87.Glaze.Game.Proof.Untested.Plan
import Ml87.Glaze.Game.Proof.Premises.Release
import Ml87.Glaze.Game.Proof.Premises.Rows
import Ml87.Glaze.JointTest.Proof.CosetMoment
-- A copy of `Glaze.Game.Proof.Untested.Nonce` at the constants of ML-DSA-87.
/-! # A nonce that no test has rejected -/
noncomputable section
namespace Glaze.Game.Untested.Proof
open Common hiding Vec
open MeasureTheory ProbabilityTheory Classical JointTest JointTest.Proof Glaze.Game.Prem Real
open Finset hiding image dens
open scoped ENNReal
namespace Nonce
variable {ρ : Row} {A : Mat} (r : ρ ∈ rows) (hA : Smooth A)
/-- A bound on the smoothing factor. -/
def E : ℝ≥0∞ := .ofReal (1 + 2⁻¹ ^ 108)
include r
theorem d1 : 0 < ρ.dev.1 := by linarith [(rowFacts r).dev.1]
theorem d2 : 0 < ρ.dev.2 := by linarith [(rowFacts r).dev.2]
theorem widths : √32 * 941 ≤ ρ.dev.1 ∧ 941 ≤ ρ.dev.2 := by
  have b : √32 ≤ 6 := sqrt_le_iff.2 (by norm_num)
  constructor <;> linarith [(rowFacts r).dev.1, (rowFacts r).dev.2]
include hA
theorem band (u w) : .ofReal ((1 - 2⁻¹ ^ 110) / (q : ℝ) ^ 2048) ≤ mass A ρ.dev u w ∧
    mass A ρ.dev u w ≤ .ofReal ((1 + 2⁻¹ ^ 110) / (q : ℝ) ^ 2048) :=
  mass_band (by norm_num) (by positivity) (by norm_num) hA (widths r).1 (widths r).2 u w
theorem mass_ne (u w) : mass A ρ.dev u w ≠ 0 ∧ mass A ρ.dev u w ≠ ⊤ :=
  ⟨((ENNReal.ofReal_pos.2 (div_pos (by norm_num) (pow_pos (by norm_num [q]) _))).trans_le (band r hA u w).1).ne',
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (band r hA u w).2⟩
theorem near (u v w) : mass A ρ.dev u w * (mass A ρ.dev v w)⁻¹ ≤ E := by
  have : mass A ρ.dev u w ≤ E * mass A ρ.dev v w := by
    refine (band r hA u w).2.trans (le_trans ?_ (mul_le_mul_right (band r hA v w).1 _))
    have K : (0 : ℝ) < (q : ℝ) ^ 2048 := pow_pos (by norm_num [q]) _
    generalize (q : ℝ) ^ 2048 = k at K
    rw [E, ← ENNReal.ofReal_mul (by norm_num), ← mul_div_assoc]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (by norm_num) K.le)
  calc _ ≤ E * mass A ρ.dev v w * (mass A ρ.dev v w)⁻¹ := by gcongr
    _ = _ := by rw [mul_assoc, ENNReal.mul_inv_cancel (mass_ne r hA v w).1 (mass_ne r hA v w).2, mul_one]
theorem coset_eq (u w y) : coset ρ A u w y = dens A ρ.dev u w y * (mass A ρ.dev u w)⁻¹ :=
  given_around (d1 r) (d2 r) u w (mass_ne r hA u w).1 y
theorem coset_image {u w y} (h : y ∈ (coset ρ A u w).support) : image A y = w :=
  not_not.1 fun c => h (by rw [coset_eq r hA, dens, if_neg c, zero_mul])
/-- An image, and then a draw on its coset. -/
theorem bind_apply (p : PMF (Common.Vec 8 Fq)) (u : Common.Vec 8 Fq → RealPair) (y : Pair) :
    (p.bind fun t => coset ρ A (u t) t) y = p (image A y) * coset ρ A (u (image A y)) (image A y) y := by
  rw [PMF.bind_apply]
  exact tsum_eq_single _ fun t ne => by rw [coset_eq r hA, dens, if_neg ne.symm, zero_mul, mul_zero]
theorem mean_bind_le (p : PMF (Common.Vec 8 Fq)) (u : Common.Vec 8 Fq → RealPair) {G : Common.Vec 8 Fq → Pair → ℝ≥0∞} {b : ℝ≥0∞}
    (h : ∀ t, mean (coset ρ A (u t) t) (G t) ≤ b) : mean (p.bind fun t => coset ρ A (u t) t) (fun y => G (image A y) y) ≤ b := by
  rw [mean_bind]
  exact mean_le _ fun t _ => (mean_congr _ fun y hy => by rw [coset_image r hA hy]).trans_le (h t)
omit r hA in
theorem density_tilt {s : ℝ} (hs : 0 < s) (x v : ℝ) :
    Smoothing.density s x * exp (v * x) = Smoothing.density s (x - s ^ 2 * v) * exp (s ^ 2 * v ^ 2 / 2) := by
  unfold Smoothing.density
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← exp_add, ← exp_add]
  congr 2; field_simp; ring
omit r hA in
theorem prod_tilt {n : ℕ} {s : ℝ} (hs : 0 < s) (y : Fin n → ℤ) (u v : Fin n → ℝ) :
    (∏ i, Smoothing.density s (y i - u i)) * exp (∑ i, v i * (y i - u i)) =
      (∏ i, Smoothing.density s (y i - (u i + s ^ 2 * v i))) * exp (s ^ 2 * (∑ i, v i ^ 2) / 2) := by
  rw [exp_sum, mul_sum, sum_div, exp_sum, ← prod_mul_distrib, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by rw [density_tilt hs, sub_sub]
/-- The exponential moments of the first part, on a coset and around any centre. -/
theorem mgf (u : RealPair) (t) (v : Common.Vec 7 ℝ) : mean (coset ρ A u t) (fun y => .ofReal (exp (∑ i, v i * (y.1 i - u.1 i)))) ≤
    E * .ofReal (exp (ρ.dev.1 ^ 2 * (∑ i, v i ^ 2) / 2)) := by
  let u' : RealPair := (fun i => u.1 i + ρ.dev.1 ^ 2 * v i, u.2)
  have e (y : Pair) : densR ρ.dev u y * exp (∑ i, v i * (y.1 i - u.1 i)) =
      densR ρ.dev u' y * exp (ρ.dev.1 ^ 2 * (∑ i, v i ^ 2) / 2) := by
    unfold densR
    rw [mul_right_comm, mul_right_comm _ _ (exp _), prod_tilt (d1 r)]
  refine le_of_eq_of_le ?_ (mul_le_mul_left (near r hA u' u t) _)
  rw [mean, mul_right_comm, mass, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun y => ?_
  rw [coset_eq r hA, mul_right_comm]
  unfold dens
  split_ifs
  · rw [← ENNReal.ofReal_mul (densR_pos (d1 r) (d2 r) _ _).le, e, ENNReal.ofReal_mul (densR_pos (d1 r) (d2 r) _ _).le]
  · simp only [zero_mul]

variable {R : Rotation} {x : Pair} {κ : Fin 128 → ℤ} (p : (ρ.checked x κ).Passes 60 54.9 0.0159925) (w : Twist R)
omit r hA in
theorem normal_eq_densR {σ : ℝ × ℝ} (h1 : 0 < σ.1) (h2 : 0 < σ.2) (y : Coef) :
    JointTest.normal (twoWidths σ.1 σ.2) (fun i => y i) = densR σ 0 (parts y) := by
  have wp : ∀ i, 0 < JointTest.Proof.width σ.1 σ.2 i := fun i => by unfold JointTest.Proof.width; split_ifs <;> assumption
  rw [twoWidths_eq, normal_diag wp, prod_split (show 7 * 256 + 8 * 256 = 15 * 256 by norm_num)]
  refine congrArg₂ (· * ·) (prod_congr rfl fun i _ => ?_) (prod_congr rfl fun i _ => ?_)
  · exact congrArg₂ Smoothing.density (congrFun (congrArg Prod.fst (parts_width σ.1 σ.2)) i) (sub_zero _).symm
  · exact congrArg₂ Smoothing.density (congrFun (congrArg Prod.snd (parts_width σ.1 σ.2)) i) (sub_zero _).symm
omit r hA in
theorem shells_le : shells ≤ ENNReal.ofReal (1 + 0.75 * 2⁻¹ ^ 67) • chiLaw 257 := by
  have a : (2 : ℝ) ^ (-67.9 : ℝ) ≤ 0.75 * 2⁻¹ ^ 67 := le_of_sq_le_sq (by
    rw [← rpow_natCast, ← rpow_mul (by norm_num)]
    exact le_trans (Glaze.Proof.two_rpow_le (x := 67.9 * 2) 135 (by norm_num) |>.trans_eq' (by norm_num)) (by norm_num)) (by norm_num)
  refine Measure.le_iff'.2 fun s => ?_
  rw [shells_eq, Measure.add_apply, Measure.smul_apply, smul_eq_mul, ENNReal.ofReal_add (by norm_num) (by norm_num), add_mul,
    ENNReal.ofReal_one, one_mul]
  exact add_le_add (inner_le s) ((extra_le s).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal a) _))
omit r hA in
theorem share_eq : (images A).share = ((q : ℝ) ^ 2048)⁻¹ := inv_pow _ _
attribute [local irreducible] images
include p
/-- The nonce against a uniform image and a centred draw on its coset. -/
theorem ratio : RatioLe (.ofReal (1 + 0.76 * 2⁻¹ ^ 67)) (unrejected ρ A x κ w) (centred₀ ρ A) := by
  intro y
  obtain ⟨y, rfl⟩ := (partsEquiv ℤ).surjective y
  change unrejected ρ A x κ w (parts y) ≤ _ * centred₀ ρ A (parts y)
  obtain ⟨c, f⟩ := exists_fit
  have s := signer r hA p f
  have hN := measurable_nonceLaw s.honest.2.1 s.honest.2.2 (show (2⁻¹ : ℝ) ^ 110 < 1 by norm_num)
  have e : unrejected ρ A x κ w (parts y) = ∫⁻ g, nonceLaw (images A) (partyAt ρ x κ c) g y ∂spherical shells := by
    have a : unrejected ρ A x κ w = (Prem.drawn ρ A x κ w c).map (·.2.2.1) := ext_mean fun φ => by
      simp only [unrejected, Prem.drawn, mean_map, mean_map', mean_bind', mean_pure', mean_const]
    have b (y' : Coef) : ind (parts y' = parts y) = ind (y' = y) := ind_congr (partsEquiv ℤ).injective.eq_iff
    rw [a, ← mean_ind_eq, mean_map, mean_drawn s.honest, ← mean_source w (hN y)]
    simp only [b, mean_const, mean_ind_eq]
  rw [e, centred₀, bind_apply r hA inside fun _ => 0]
  by_cases i : Inside (image A (parts y))
  swap
  · have z (g) := nonceLaw_zero s.honest.2.1 s.honest.2.2 (by norm_num) g (y := y) fun c => i (images_image A y ▸ (mem_good A _).1 c)
    simp only [z, lintegral_zero, zero_le]
  have := shells_prob
  have a := ((Proof.paddedNonce _ _ _ (images A) _ _ (by norm_num) s.honest).2.2 (fun _ => 1) measurable_const y
    (images_image A y ▸ (mem_good A _).2 i)).2
  simp only [mul_one, lintegral_const, measure_univ] at a
  rw [s.cov, normal_eq_densR (d1 r) (d2 r), ← spherical_chi, share_eq] at a
  change _ ≤ _ * ENNReal.ofReal (_ / (_ * Prem.kept A)) at a
  refine ((lintegral_mono' (spherical_le shells_le) le_rfl).trans_eq (by rw [lintegral_smul_measure, smul_eq_mul])).trans
    ((mul_le_mul_right a _).trans ?_)
  rw [inside_good A i, coset_eq r hA, dens, if_pos rfl]
  refine le_trans ?_ (mul_le_mul_right (mul_le_mul_right (mul_le_mul_right (ENNReal.inv_le_inv.2 (band r hA 0 _).2) _) _) _)
  have K : (0 : ℝ) < (q : ℝ) ^ 2048 := pow_pos (by norm_num [q]) _
  have G := size_pos' A
  have D := densR_pos (d1 r) (d2 r) 0 (parts y)
  generalize (q : ℝ) ^ 2048 = k at K
  generalize densR ρ.dev 0 (parts y) = d at D
  generalize Prem.kept A = n at G
  rw [← ENNReal.ofReal_inv_of_pos (by positivity)]
  simp (disch := positivity) only [← ENNReal.ofReal_mul]
  refine ENNReal.ofReal_le_ofReal ?_
  have : (1 + 0.75 * 2⁻¹ ^ 67) * (1 - 2⁻¹ ^ 110 : ℝ)⁻¹ ≤ (1 + 0.76 * 2⁻¹ ^ 67) * (1 + 2⁻¹ ^ 110)⁻¹ := by norm_num
  calc _ = (1 + 0.75 * 2⁻¹ ^ 67) * (1 - 2⁻¹ ^ 110 : ℝ)⁻¹ * (d * k / n) := by field_simp
    _ ≤ (1 + 0.76 * 2⁻¹ ^ 67) * (1 + 2⁻¹ ^ 110 : ℝ)⁻¹ * (d * k / n) := by gcongr
    _ = _ := by field_simp
omit r hA p in
theorem ofReal_half (n : ℕ) : ENNReal.ofReal (1 + 2⁻¹ ^ n) = 1 + 2⁻¹ ^ n := by
  rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
omit p in
theorem to_kept : RatioLe (E ^ 2) (centred₀ ρ A) (given (around ρ.dev 0) fun y => Inside (image A y)) := by
  have s := Smoothing.even_smooths _ _ _ A (by positivity) (by norm_num) (by norm_num) hA (fun _ => ρ.dev.1, fun _ => ρ.dev.2) 0
    (fun _ => (widths r).1) fun _ => (widths r).2
  have e : ENNReal.ofReal ((1 + 2⁻¹ ^ 110) / (1 - 2⁻¹ ^ 110)) ≤ E := ENNReal.ofReal_le_ofReal (by norm_num)
  dsimp only at s
  have n : RatioLe (E ^ 2) inside (given ((around ρ.dev 0).map (image A)) Inside) := by
    unfold inside around
    rw [sq]
    exact (s.2.mono e).given (s.1.mono e) _
  intro y
  rw [centred₀, bind_apply r hA inside fun _ => 0, split_given _ (image A) Inside y, ← mul_assoc]
  exact mul_le_mul_left (n _) _
end Nonce
open Nonce

theorem unrejected' : Unrejected := fun _ r _ _ _ _ w _ hA p => ((ratio r hA p w).trans (to_kept r hA)).mono (by
  rw [E, ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ofReal_half]
  exact ENNReal.ofReal_le_ofReal (by norm_num))
theorem nearCentred : NearCentred := fun _ r _ _ _ _ w _ hA p => (ratio r hA p w).mono (by
  rw [← ofReal_half]; exact ENNReal.ofReal_le_ofReal (by norm_num))
theorem cosetMgf : CosetMgf := fun _ r _ hA t => ⟨fun _ => coset_image r hA, fun v => by
  simpa only [E, ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 1 + 2⁻¹ ^ 108 by norm_num), Prod.fst_zero, Pi.zero_apply, sub_zero] using mgf r hA 0 t v⟩

end Glaze.Game.Untested.Proof
