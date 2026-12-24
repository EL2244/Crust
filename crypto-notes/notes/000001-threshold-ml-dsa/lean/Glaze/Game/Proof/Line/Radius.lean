import Glaze.Game.Proof.Line.RadiusTools
/-! # The radius -/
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

/-- The distribution of the radius. -/
def law (far : Bool) : Measure ℝ := if far then (chiLaw 257)[|(Set.Ico (endAt 0) (endAt 63))ᶜ] else chiLaw 257
theorem law_eq (far : Bool) : law far = (ENNReal.ofReal (mass far))⁻¹ • (chiLaw 257).restrict (allowed far) := by
  cases far
  · simp [law, mass, allowed]
  · rw [← (mass_spec true).2.2.2]; rfl
theorem mass_pos (far : Bool) : 0 < mass far := lt_of_lt_of_le (by positivity) (mass_spec far).1
instance (far : Bool) : IsProbabilityMeasure (law far) := ⟨by
  rw [law_eq, Measure.smul_apply, Measure.restrict_apply_univ, (mass_spec far).2.2.2, smul_eq_mul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (mass_pos far)).ne' ENNReal.ofReal_ne_top]⟩
theorem law_tail (far : Bool) : law far (Set.Ioo 0 64)ᶜ ≤ .ofReal (2⁻¹ ^ 400) := by
  have a := Prem.chi_tail 256 (a := 2⁻¹) (c := (600 : ℕ)) (by norm_num) (measurableSet_Ioo (a := (0 : ℝ)) (b := 64)).compl fun r hr r0 => by
    have : 64 ≤ r := not_lt.1 fun k => hr ⟨r0, k⟩
    push_cast; nlinarith
  have m := mass_pos far
  rw [law_eq, Measure.smul_apply, smul_eq_mul, mul_comm, ← div_eq_mul_inv, ENNReal.div_le_iff (ENNReal.ofReal_pos.2 m).ne' ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_mul (by positivity)]
  refine (Measure.restrict_le_self _).trans (a.trans (ENNReal.ofReal_le_ofReal ?_))
  exact (mul_le_mul_of_nonneg_right (Prem.exp_neg_nat_le 600) (by positivity)).trans
    (le_trans (by norm_num) (mul_le_mul_of_nonneg_left (mass_spec far).1 (by positivity)))
/-- The chance that a try at the radius `x` is kept. -/
def kept (far : Bool) : ℝ → ℝ≥0∞ := (allowed far ∩ Set.Ioo 0 64).indicator fun x => .ofReal (chiDensity 257 x / (2 ^ 10 * mass far * whole))
theorem measurable_kept (far : Bool) : Measurable (kept far) :=
  ((Pingo.Scores.Proof.continuous_chiDensity 257).measurable.div_const _).ennreal_ofReal.indicator ((mass_spec far).2.2.1.inter measurableSet_Ioo)
theorem ratio_le (far : Bool) {x : ℝ} (hx : x ∈ allowed far) (x0 : 0 ≤ x) (x1 : x ≤ 64) : chiDensity 257 x / (2 ^ 10 * mass far * whole) ≤ 1 := by
  have := mass_pos far; have := whole_spec.1
  exact (div_le_one (by positivity)).2 (density_le far hx x0 x1)
theorem kept_le (far : Bool) (x : ℝ) : kept far x ≤ 1 := by
  unfold kept
  by_cases h : x ∈ allowed far ∩ Set.Ioo 0 64
  · rw [Set.indicator_of_mem h]; exact ENNReal.ofReal_le_one.2 (ratio_le far h.1 h.2.1.le h.2.2.le)
  · rw [Set.indicator_of_notMem h]; exact zero_le
theorem kept_law (far : Bool) : (volume[|Set.Ico (0 : ℝ) 64]).withDensity (kept far) = ENNReal.ofReal (2⁻¹ ^ 16) • (law far).restrict (Set.Ioo 0 64) := by
  have m := mass_pos far; have w := whole_spec.1; have A := (mass_spec far).2.2.1
  have e : (fun x => ENNReal.ofReal (chiDensity 257 x / (2 ^ 10 * mass far * whole))) =
      ENNReal.ofReal (2 ^ 10 * mass far * whole)⁻¹ • fun x => ENNReal.ofReal (chiDensity 257 x) := funext fun x => by
    rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity), div_eq_inv_mul]
  rw [ProbabilityTheory.cond, kept, withDensity_smul_measure, withDensity_indicator (A.inter measurableSet_Ioo), e, withDensity_smul _ measurable_density,
    Measure.restrict_restrict (A.inter measurableSet_Ioo), law_eq, chi_eq, Measure.restrict_smul, Measure.restrict_smul, Measure.restrict_smul,
    Measure.restrict_restrict measurableSet_Ioo, restrict_withDensity (measurableSet_Ioo.inter A), Measure.restrict_restrict (measurableSet_Ioo.inter A),
    smul_smul, smul_smul, smul_smul, Real.volume_Ico, ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_inv_of_pos m, ← ENNReal.ofReal_inv_of_pos w,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  · field_simp; norm_num
  · congr 1; ext x
    exact ⟨fun h => ⟨⟨h.1.2, h.1.1⟩, h.1.2.1⟩, fun h => ⟨⟨h.1.2, h.1.1⟩, h.1.1.1.le, h.1.1.2⟩⟩

theorem lt_fix {b : ℤ} {x e S : ℝ} (hS : S = 2 ^ 640) (lo : (b : ℝ) ≤ S * x) (hi : S * x < b + 1) (h : x ∉ Set.Icc (e - S⁻¹) e) : b < fix 640 e ↔ x < e := by
  have S0 : 0 < S := by rw [hS]; positivity
  rw [← Int.add_one_le_iff, fix, Int.le_floor, ← hS]; push_cast
  refine ⟨fun k => lt_of_mul_lt_mul_left (hi.trans_le k) S0.le, fun k => ?_⟩
  have := mul_lt_mul_of_pos_left (not_le.1 fun j => h ⟨j, k.le⟩) S0
  rw [mul_sub, mul_inv_cancel₀ S0.ne'] at this
  linarith
/-- Where a try and its cell may differ on the ends. -/
def bad (S : ℝ) : Set ℝ := (Set.Ioo 0 64)ᶜ ∪ (Set.Icc (endAt 0 - S⁻¹) (endAt 0) ∪ Set.Icc (endAt 63 - S⁻¹) (endAt 63))
theorem bad_le {S : ℝ} (hS : S = 2 ^ 640) : (volume[|Set.Ico (0 : ℝ) 64]) (bad S) ≤ .ofReal (2⁻¹ ^ 500) := by
  have S0 : 0 < S := by rw [hS]; positivity
  have a : (volume.restrict (Set.Ico (0 : ℝ) 64)) (Set.Ioo 0 64)ᶜ = 0 := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ico, Measure.restrict_apply measurableSet_Ioo.compl]; simp
  have b (e : ℝ) : (volume.restrict (Set.Ico (0 : ℝ) 64)) (Set.Icc (e - S⁻¹) e) ≤ .ofReal S⁻¹ :=
    (Measure.restrict_le_self _).trans (by rw [Real.volume_Icc, sub_sub_cancel])
  rw [ProbabilityTheory.cond, Measure.smul_apply, smul_eq_mul]
  refine (mul_le_of_le_one_left zero_le (ENNReal.inv_le_one.2 (by simp))).trans ((measure_union_le _ _).trans ?_)
  rw [a, zero_add]
  refine (measure_union_le _ _).trans ((add_le_add (b _) (b _)).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), hS]
  exact ENNReal.ofReal_le_ofReal (by norm_num)
theorem beyond_iff {b : ℤ} {x S : ℝ} (hS : S = 2 ^ 640) (lo : (b : ℝ) ≤ S * x) (hi : S * x < b + 1) (h : x ∉ bad S) :
    Beyond b ↔ x ∉ Set.Ico (endAt 0) (endAt 63) := by
  rw [Beyond, lt_fix hS lo hi fun k => h (.inr (.inl k)), ← not_lt, lt_fix hS lo hi fun k => h (.inr (.inr k)), Set.mem_Ico, not_and_or, not_le]
theorem coin_close (far : Bool) {b : ℤ} {x S : ℝ} (hS : S = 2 ^ 640) (lo : (b : ℝ) ≤ S * x) (hi : S * x < b + 1) (x0 : 0 ≤ x) (x1 : x ≤ 64) (hx : x ∈ allowed far) :
    let E := (fix 640 (2 ^ 10 * mass far * whole / peak)).toNat
    0 < E ∧ |(height b : ℝ) / E - chiDensity 257 x / (2 ^ 10 * mass far * whole)| ≤ 2⁻¹ ^ 500 := by
  intro E
  have m := mass_pos far; have w := whole_spec.1; have p := peak_pos
  have h := height_near hS x0 x1 lo hi
  have t1 := ratio_le far hx x0 x1
  have t0 : 0 ≤ chiDensity 257 x / (2 ^ 10 * mass far * whole) := div_nonneg (density_nonneg x) (by positivity)
  have k : 2⁻¹ ^ 77 ≤ 2 ^ 10 * mass far * whole / peak := by
    rw [le_div_iff₀ p]; nlinarith [(mass_spec far).1, peak_le, mul_le_mul (mass_spec far).1 peak_le p.le m.le]
  have e : chiDensity 257 x / peak = chiDensity 257 x / (2 ^ 10 * mass far * whole) * (2 ^ 10 * mass far * whole / peak) := by field_simp
  have f := fix_toNat hS (x := 2 ^ 10 * mass far * whole / peak) (by positivity)
  change _ ≤ (E : ℝ) ∧ (E : ℝ) ≤ _ at f
  rw [e] at h
  have big : (2 : ℝ) ^ 562 ≤ E := le_trans (by rw [hS]; norm_num) ((sub_le_sub_right (mul_le_mul_of_nonneg_left k (by rw [hS]; positivity)) 1).trans f.1)
  have E0 : (0 : ℝ) < E := lt_of_lt_of_le (by positivity) big
  refine ⟨by exact_mod_cast E0, ?_⟩
  generalize chiDensity 257 x / (2 ^ 10 * mass far * whole) = t at *
  generalize 2 ^ 10 * mass far * whole / peak = κ at *
  rw [div_sub' E0.ne', abs_div, abs_of_pos E0, div_le_iff₀ E0]
  refine le_trans (b := 2 ^ 41 + 1) ?_ (le_trans (by norm_num) (mul_le_mul_of_nonneg_left big (by positivity)))
  rw [abs_le] at h ⊢
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left f.1 t0, mul_le_mul_of_nonneg_left f.2 t0, h.1, h.2]
end Radius
open Radius

theorem radiusNear : RadiusNear := fun far => by
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = 2 ^ 640 := ⟨_, rfl⟩
  have S0 : 0 < S := by rw [hS]; positivity
  have first := Shadows.even 0 646 640
  rw [show ((0 : ℤ) : ℝ) / 2 ^ 640 = 0 by simp, show (((0 : ℤ) : ℝ) + 2 ^ 646) / 2 ^ 640 = 64 by norm_num, ← hS] at first
  have : IsProbabilityMeasure volume[|Set.Ico (0 : ℝ) 64] := cond_isProbabilityMeasure_of_finite (by simp) (by simp)
  have main := (first.avoid (bad_le hS)).target (ν := law far) (measurable_kept far) (kept_le far) (η := .ofReal (2⁻¹ ^ 500))
    (ok := fun r => if far ∧ ¬ Beyond r then pure false else chance (height r) (fix 640 (2 ^ 10 * mass far * whole / peak)).toNat)
    (fun b x ⟨⟨lo, hi⟩, good⟩ => by
      have x0 : x ∈ Set.Ioo (0 : ℝ) 64 := not_not.1 fun k => good (.inl k)
      have iff : (far ∧ ¬ Beyond b) ↔ x ∉ allowed far := by
        rw [beyond_iff hS lo hi good]; cases far <;> simp [allowed]
      unfold Radius.kept
      by_cases hx : x ∈ allowed far
      · obtain ⟨E0, close⟩ := coin_close far hS lo hi x0.1.le x0.2.le hx
        rw [if_neg fun k => iff.1 k hx, Set.indicator_of_mem (Set.mem_inter hx x0)]
        exact chance_close E0 (div_nonneg (density_nonneg x) (by have := mass_pos far; have := whole_spec.1; positivity)) (ratio_le far hx x0.1.le x0.2.le) close
      · rw [if_pos (iff.2 hx), Set.indicator_of_notMem fun k : x ∈ allowed far ∩ _ => hx k.1]
        exact ⟨le_trans (le_of_eq (PMF.pure_apply_of_ne _ _ (by decide))) zero_le, zero_le⟩)
    measurableSet_Ioo (law_tail far) (kept_law far) (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top (a := .ofReal (15 / 2 ^ 20))
    (by
      rw [zero_add, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)) (3 * 2 ^ 22) 0
  refine main.mono (fun b _ x ⟨⟨⟨lo, hi⟩, good⟩, _⟩ => ⟨?_, ?_, beyond_iff hS lo hi good⟩) ?_
  · rw [inv_pow, ← hS, div_sub' S0.ne', abs_div, abs_of_pos S0, div_le_iff₀ S0, inv_mul_cancel₀ S0.ne', abs_le]
    constructor <;> linarith
  · have x0 : x ∈ Set.Ioo (0 : ℝ) 64 := not_not.1 fun k => good (.inl k)
    rw [abs_of_pos x0.1]; exact x0.2.le
  · have t : (1 - ENNReal.ofReal (15 / 2 ^ 20)) ^ (3 * 2 ^ 22) ≤ 2⁻¹ ^ 252 := tries_le (by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by norm_num))
    refine (add_le_add (add_le_add t le_rfl) le_rfl).trans ?_
    rw [zero_add, half_pow, half_pow, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)

end Glaze.Game.Line
