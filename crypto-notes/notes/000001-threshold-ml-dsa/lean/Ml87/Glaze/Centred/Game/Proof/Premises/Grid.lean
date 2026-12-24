import Ml87.Glaze.Centred.Game.Proof.Premises.Sums
import Glaze.Proof.CombLow
import Ml87.Glaze.Common.Tools.GaussMeasure
-- A copy of `Glaze.Centred.Game.Proof.Premises.Grid` at the constants of ML-DSA-87.
/-! # Normal masses on the grid of scores, and the comb -/
noncomputable section
namespace Glaze.Game.Prem
open Common hiding Vec
open MeasureTheory ProbabilityTheory Classical JointTest JointTest.Proof Real
open Finset hiding image
open scoped ENNReal

namespace Grid

theorem unit_mem : 0 < unit ∧ unit ≤ 2⁻¹ ^ 37 := by
  have h := Real.log_two_lt_d9
  have h0 := Real.log_pos one_lt_two
  unfold unit
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  norm_num; linarith
theorem r2_le : r2 ≤ s2 := le_add_of_nonneg_right (by positivity)
theorem nine_le {V : ℝ} (h : r2 / 2 ≤ V) : 9 * unit ^ 2 ≤ V := by
  have := pow_le_pow_left₀ unit_mem.1.le unit_mem.2 2
  unfold r2 at h
  norm_num at this h ⊢; linarith
theorem r2_pos : 0 < r2 := by unfold r2; positivity

/-- The product of two normal densities, as a density of the sum times a conditional density. -/
theorem pdf_mul {s V : ℝ} (hs : 0 < s) (hV : 0 < V) (a m x t : ℝ) :
    gaussianPDFReal m V.toNNReal t * gaussianPDFReal a s.toNNReal (x - t) =
      gaussianPDFReal (a + m) (s + V).toNNReal x *
        gaussianPDFReal (m + V * (x - a - m) / (s + V)) (s * V / (s + V)).toNNReal t := by
  have h1 : 0 < s + V := by positivity
  have h2 : 0 < s * V / (s + V) := by positivity
  simp only [gaussianPDFReal, Real.coe_toNNReal _ hs.le, Real.coe_toNNReal _ hV.le, Real.coe_toNNReal _ h1.le,
    Real.coe_toNNReal _ h2.le]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (√(2 * π * (s + V)))⁻¹, ← exp_add, ← exp_add, ← mul_inv, ← mul_inv,
    ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
  congr 2
  · congr 1; field_simp
  · field_simp; ring

theorem onGrid_eq (m : ℝ) {V : ℝ} (hV : 0 < V) (n : ℤ) :
    onGrid m V n = .ofReal (Gauss.rho (√V / unit) (n - m / unit) / (√V / unit * √(2 * π))) := by
  have hu := unit_mem.1
  have hs := Real.sqrt_pos.2 hV
  unfold onGrid gaussianPDFReal Gauss.rho
  rw [Real.coe_toNNReal _ hV.le, Real.sqrt_mul (by positivity), div_pow, Real.sq_sqrt hV.le]
  congr 1
  rw [show -((n : ℝ) - m / unit) ^ 2 / (2 * (V / unit ^ 2)) = -(n * unit - m) ^ 2 / (2 * V) by field_simp]
  field_simp

theorem theta_within {s : ℝ} (hs : 3 ≤ s) (u : ℝ) :
    Gauss.theta s u ≤ (1 + 2⁻¹ ^ 200) * (s * √(2 * π)) ∧ s * √(2 * π) ≤ (1 + 2⁻¹ ^ 200) * Gauss.theta s u := by
  obtain ⟨h1, h2⟩ := Gauss.theta_mem (by norm_num) hs u
  have d0 := Gauss.delta_nonneg 3
  have d : Gauss.delta 3 ≤ 2⁻¹ ^ 201 := Gauss.delta_three_le.trans <| by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg two_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  have c : 0 < s * √(2 * π) := by positivity
  have e : (2⁻¹ : ℝ) ^ 200 = 2 * 2⁻¹ ^ 201 := by norm_num
  have e1 : (2⁻¹ : ℝ) ^ 201 ≤ 2⁻¹ := by norm_num
  have e0 : (0 : ℝ) < 2⁻¹ ^ 201 := by positivity
  rw [e]
  generalize (2⁻¹ : ℝ) ^ 201 = η at *
  generalize s * √(2 * π) = c' at *
  refine ⟨by nlinarith, ?_⟩
  have : c' * (1 - η) ≤ Gauss.theta s u := by nlinarith
  calc c' ≤ (1 + 2 * η) * (c' * (1 - η)) := by nlinarith [mul_pos c e0]
    _ ≤ _ := by gcongr

theorem factor_eq : (1 + 2⁻¹ ^ 200 : ℝ≥0∞) = .ofReal (1 + 2⁻¹ ^ 200) := by
  rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

theorem within_ofReal {x y : ℝ} (h : x ≤ (1 + 2⁻¹ ^ 200) * y) (h' : y ≤ (1 + 2⁻¹ ^ 200) * x) :
    Within (1 + 2⁻¹ ^ 200) (.ofReal x) (.ofReal y) := by
  rw [factor_eq]
  constructor <;> rw [← ENNReal.ofReal_mul (by positivity)] <;> exact ENNReal.ofReal_le_ofReal ‹_›

theorem three_le {V : ℝ} (hV : 9 * unit ^ 2 ≤ V) : 3 ≤ √V / unit := by
  rw [le_div_iff₀ unit_mem.1]
  exact Real.le_sqrt_of_sq_le (by linarith)

/-- A wide discrete Gaussian has the masses of the normal density. -/
theorem gauss_within (m : ℝ) {V : ℝ} (hV : 9 * unit ^ 2 ≤ V) (n : ℤ) :
    Within (1 + 2⁻¹ ^ 200) (gauss (√V / unit) (m / unit) n) (onGrid m V n) := by
  have hu := unit_mem.1
  have h3 := three_le hV
  have hs : 0 < √V / unit := by linarith
  obtain ⟨h1, h2⟩ := theta_within h3 (m / unit)
  have ht := Gauss.theta_pos hs (m / unit)
  have hr := Gauss.rho_pos (√V / unit) (n - m / unit)
  rw [Gauss.gauss_apply hs.ne', onGrid_eq m (lt_of_lt_of_le (by positivity) hV)]
  refine within_ofReal ?_ ?_ <;> rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)] <;> nlinarith

/-- The masses of a wide normal density sum to one. -/
theorem tsum_onGrid (m : ℝ) {V : ℝ} (hV : 9 * unit ^ 2 ≤ V) : Within (1 + 2⁻¹ ^ 200) (∑' n, onGrid m V n) 1 := by
  simpa only [PMF.tsum_coe] using (Within.tsum (gauss_within m hV)).symm

theorem conv_onGrid (m m' : ℝ) {V V' : ℝ} (hV : r2 ≤ V) (hV' : r2 ≤ V') (v : ℤ) :
    Within (1 + 2⁻¹ ^ 200) (∑' n, onGrid m V n * onGrid m' V' (v - n)) (onGrid (m' + m) (V' + V) v) := by
  have h0 := r2_pos
  have hu := unit_mem.1
  have e : ∀ n, onGrid m V n * onGrid m' V' (v - n) =
      onGrid (m' + m) (V' + V) v * onGrid (m + V * (v * unit - m' - m) / (V' + V)) (V' * V / (V' + V)) n := fun n => by
    unfold onGrid
    rw [← ENNReal.ofReal_mul (mul_nonneg hu.le (gaussianPDFReal_nonneg ..)),
      ← ENNReal.ofReal_mul (mul_nonneg hu.le (gaussianPDFReal_nonneg ..)), mul_mul_mul_comm, mul_mul_mul_comm unit _ unit,
      ← pdf_mul (by linarith) (by linarith), Int.cast_sub, sub_mul]
  simp only [e]
  rw [ENNReal.tsum_mul_left]
  have := (Within.refl (onGrid (m' + m) (V' + V) v)).mul (tsum_onGrid (m + V * (v * unit - m' - m) / (V' + V))
    (V := V' * V / (V' + V)) (nine_le (by rw [le_div_iff₀ (by linarith)]; nlinarith)))
  rwa [one_mul, mul_one] at this

theorem lintegral_onGrid (a m : ℝ) {s V : ℝ} (hs : 0 < s) (hV : 0 ≤ V) (n : ℤ) :
    ∫⁻ t, onGrid (a + t) s n ∂gaussianReal m V.toNNReal = onGrid (a + m) (s + V) n := by
  have hu := unit_mem.1
  have mg : Measurable fun t => onGrid (a + t) s n := by unfold onGrid gaussianPDFReal; fun_prop
  rcases hV.eq_or_lt with rfl | hV
  · rw [Real.toNNReal_zero, gaussianReal_zero_var, lintegral_dirac' _ mg, add_zero]
  have h2 : 0 < s * V / (s + V) := by positivity
  rw [gaussianReal_of_var_ne_zero _ (by simpa using hV), lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF ..) mg]
  have e : ∀ t, (gaussianPDF m V.toNNReal * fun t => onGrid (a + t) s n) t = onGrid (a + m) (s + V) n *
      gaussianPDF (m + V * (n * unit - a - m) / (s + V)) (s * V / (s + V)).toNNReal t := fun t => by
    simp only [Pi.mul_apply, onGrid, gaussianPDF]
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg ..), ← ENNReal.ofReal_mul (mul_nonneg hu.le (gaussianPDFReal_nonneg ..)),
      gaussianPDFReal_shift, mul_left_comm, pdf_mul hs hV, mul_assoc]
  rw [lintegral_congr e, lintegral_const_mul _ (measurable_gaussianPDF ..), lintegral_gaussianPDF_eq_one _ (by simpa using h2),
    mul_one]

theorem sum_onGrid : ∀ (N : ℕ) (ι : Type) [Fintype ι] (m V : ι → ℝ), Fintype.card ι = N + 1 → (∀ i, r2 ≤ V i) → ∀ v,
    Within ((1 + 2⁻¹ ^ 200) ^ N) (sumMass (fun i => onGrid (m i) (V i)) v) (onGrid (∑ i, m i) (∑ i, V i) v)
  | 0, ι, _, m, V, hc, _, v => by
    obtain ⟨_⟩ := Fintype.card_eq_one_iff_nonempty_unique.1 hc
    rw [sumMass, tsum_eq_single fun _ => v]
    · simpa using Within.refl _
    · intro n hn
      rw [if_neg fun h => hn (funext fun i => by rw [← h, Fintype.sum_unique, Subsingleton.elim i default])]
  | N + 1, ι, _, m, V, hc, hV, v => by
    obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    have hc' : Fintype.card {j // j ≠ i} = N + 1 := by simp [hc]
    obtain ⟨j⟩ : Nonempty {j // j ≠ i} := Fintype.card_pos_iff.1 (by omega)
    have ih := sum_onGrid N {j // j ≠ i} (fun j => m j) (fun j => V j) hc' fun j => hV j
    have hs : r2 ≤ ∑ j : {j // j ≠ i}, V j :=
      (hV j).trans (single_le_sum (f := fun j : {j // j ≠ i} => V j) (fun j _ => r2_pos.le.trans (hV j)) (mem_univ j))
    rw [sumMass_erase _ i, Fintype.sum_eq_add_sum_subtype_ne m i, Fintype.sum_eq_add_sum_subtype_ne V i, pow_succ]
    refine Within.trans ?_ (conv_onGrid _ _ hs (hV i) v)
    simpa only [mul_one] using Within.tsum fun n => (ih n).mul (Within.refl (onGrid (m i) (V i) (v - n)))

end Grid
open Grid

theorem measurable_dithered (n : ℤ) : Measurable fun θ => dithered θ n := by
  have hu := unit_mem.1
  have hs : √(2⁻¹ ^ 28 + unit ^ 2 / 12) / unit ≠ 0 := by positivity
  simp only [dithered, Gauss.gauss_apply hs]
  exact ((Gauss.measurable_dpm _ n).comp (by fun_prop)).ennreal_ofReal
/-- The dither has the masses of a normal density. -/
theorem dithered_within (θ : ℝ) (n : ℤ) : Within (1 + 2⁻¹ ^ 200) (dithered θ n) (onGrid (θ - r2 / 2) s2 n) := by
  have := gauss_within (θ - r2 / 2) (V := s2) (nine_le (by linarith [r2_le, r2_pos])) n
  rwa [dithered, show (2⁻¹ : ℝ) ^ 29 = r2 / 2 by unfold r2; norm_num]
/-- The dither after a normal value. -/
theorem lintegral_dithered_within (θ m : ℝ) {V : ℝ} (hV : 0 ≤ V) (n : ℤ) :
    Within (1 + 2⁻¹ ^ 200) (∫⁻ t, dithered (θ + t) n ∂gaussianReal m V.toNNReal) (onGrid (θ + m - r2 / 2) (s2 + V) n) := by
  have hk : (1 + 2⁻¹ ^ 200 : ℝ≥0∞) ≠ ⊤ := factor_eq ▸ ENNReal.ofReal_ne_top
  rw [add_sub_right_comm, ← lintegral_onGrid _ _ (r2_pos.trans_le r2_le) hV]
  constructor <;> rw [← lintegral_const_mul' _ _ hk] <;> refine lintegral_mono fun t => ?_ <;> rw [← add_sub_right_comm]
  exacts [(dithered_within _ n).1, (dithered_within _ n).2]
/-- A sum of wide normal values on the grid is normal. -/
theorem sumMass_onGrid {ι : Type} [Fintype ι] [Nonempty ι] (m V : ι → ℝ) (hV : ∀ i, r2 ≤ V i) (v : ℤ) :
    Within ((1 + 2⁻¹ ^ 200) ^ Fintype.card ι) (sumMass (fun i => onGrid (m i) (V i)) v) (onGrid (∑ i, m i) (∑ i, V i) v) := by
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α := ι))
  exact (sum_onGrid N ι m V hN hV v).mono (pow_le_pow_right₀ le_self_add (by omega))
/-- The comb after a normal value of variance `V ≥ D₀²` and mean `a - V/2`. -/
theorem terms_onGrid (a : ℝ) {V : ℝ} (hV : 0.0159925 ^ 2 ≤ V) (v : ℤ) : ∃ e : ℝ, |e| ≤ 2 ^ (-40.5 : ℝ) ∧
    terms Set.univ (onGrid (a - V / 2) V) v = .ofReal (unit * level combTable * exp (a - v * unit) * (1 + e)) := by
  have hu := unit_mem.1
  have hD : 0.0159925 ≤ √V := Real.le_sqrt_of_sq_le hV
  have hD0 : √V ≠ 0 := (lt_of_lt_of_le (by norm_num) hD).ne'
  have hsq : √V ^ 2 = V := Real.sq_sqrt (le_trans (by positivity) hV)
  obtain ⟨e, he⟩ := comb' 128 combTable √V (by norm_num) hD0
  refine ⟨e (v * unit - a), ((he _).2.trans (Glaze.Proof.ripple_anti _ (by norm_num) (by norm_num) hD)).trans Glaze.Proof.Low.ripple_low, ?_⟩
  have hnn : ∀ (K : ℤ) (J : Fin 128), 0 ≤ (2 : ℝ) ^ (-(K + 1)) / (128 : ℕ) *
      gaussianPDFReal (-√V ^ 2 / 2) (√V ^ 2).toNNReal (v * unit - a - (K * log 2 + combTable J)) := fun K J =>
    mul_nonneg (by positivity) (gaussianPDFReal_nonneg ..)
  rw [mul_assoc, mul_assoc, ← mul_assoc (level _), ← neg_sub (v * unit) a, ← (he _).1, ENNReal.ofReal_mul hu.le, combDensity,
    ENNReal.ofReal_tsum_of_nonneg (fun K => sum_nonneg fun J _ => hnn K J) (summable_comb_terms _ _ hD0 _),
    ← ENNReal.tsum_mul_left, terms, tsum_univ fun K : ℤ => ∑ J : Fin 128,
      2 ^ (-(K + 1)) / 128 * onGrid (a - V / 2) V (v - K * (3 * 2 ^ 37) - combIntegers.getD J 0)]
  refine tsum_congr fun K => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun J _ => hnn K J, mul_sum]
  refine sum_congr rfl fun J _ => ?_
  have e2 : ((v - K * (3 * 2 ^ 37) - combIntegers.getD J 0 : ℤ) : ℝ) * unit - a = v * unit - a - (K * log 2 + combTable J) := by
    have : log 2 = 3 * 2 ^ 37 * unit := by unfold unit; field_simp
    rw [this, combTable]; push_cast; ring
  rw [onGrid, hsq, show a - V / 2 = -V / 2 + a by ring, gaussianPDFReal_shift, e2, ENNReal.ofReal_mul hu.le,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos (by positivity), ← Real.rpow_intCast,
    ← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.rpow_intCast, mul_left_comm]
  simp
/-- **The comb after scores.** Let each mass lie within `k` of the dither after a normal value of variance `D i ≥ D₀²` around
`θ i - D i / 2`. Then the sum with `E_∞` is exponential up to the ripple. -/
theorem comb_sum {ι : Type} [Fintype ι] [Nonempty ι] {f : ι → ℤ → ℝ≥0∞} {k : ℝ≥0∞} (θ D : ι → ℝ) (hD : ∀ i, 0.0159925 ^ 2 ≤ D i)
    (hf : ∀ i n, Within k (f i n) (∫⁻ t, dithered (θ i + t) n ∂gaussianReal (-D i / 2) (D i).toNNReal)) (v : ℤ) :
    ∃ e : ℝ, |e| ≤ 2 ^ (-40.5 : ℝ) ∧ Within ((k * (1 + 2⁻¹ ^ 200) ^ 2) ^ Fintype.card ι) (terms Set.univ (sumMass f) v)
      (.ofReal (unit * level combTable * exp (∑ i, θ i + Fintype.card ι * unit ^ 2 / 24 - v * unit) * (1 + e))) := by
  have h0 : ∀ i, 0 ≤ D i := fun i => le_trans (by positivity) (hD i)
  have hs := r2_pos.trans_le r2_le
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨e, he, h⟩ := terms_onGrid (∑ i, θ i + Fintype.card ι * unit ^ 2 / 24) (V := ∑ i, (s2 + D i))
    (((hD i).trans (le_add_of_nonneg_left hs.le)).trans
      (single_le_sum (f := fun i => s2 + D i) (fun i _ => add_nonneg hs.le (h0 i)) (mem_univ i))) v
  refine ⟨e, he, ?_⟩
  have w : ∀ n, Within ((k * (1 + 2⁻¹ ^ 200) ^ 2) ^ Fintype.card ι) (sumMass f n)
      (onGrid (∑ i, θ i + Fintype.card ι * unit ^ 2 / 24 - (∑ i, (s2 + D i)) / 2) (∑ i, (s2 + D i)) n) := fun n => by
    have := (Within.sumMass (fun i n => (hf i n).trans (lintegral_dithered_within (θ i) (-D i / 2) (h0 i) n)) n).trans
      (sumMass_onGrid (fun i => θ i + -D i / 2 - r2 / 2) (fun i => s2 + D i) (fun i => r2_le.trans (le_add_of_nonneg_right (h0 i))) n)
    rw [← mul_pow, mul_assoc, ← sq] at this
    convert this using 2
    simp only [sum_add_distrib, sum_sub_distrib, ← sum_div, sum_neg_distrib, sum_const, card_univ, nsmul_eq_mul, s2, r2]
    ring
  rw [← h]
  exact ⟨terms_le (fun n => (w n).1) v, terms_le (fun n => (w n).2) v⟩

end Glaze.Game.Prem
