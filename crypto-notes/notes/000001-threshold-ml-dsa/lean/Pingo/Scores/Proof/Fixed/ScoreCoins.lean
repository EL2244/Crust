import Pingo.Scores.Proof.Fixed.Ramp
import Pingo.Scores.Proof.Exact
import Pingo.Scores.Statement.Fixed

/-! # The words of the score as digits of its real coins, and the tails of the exact score -/
noncomputable section
namespace Pingo.Scores.Fixed
open MeasureTheory ProbabilityTheory Real Classical Pingo.Coin Pingo.Scores.Proof
open Common
open scoped ENNReal

theorem bits_apply (n : ℕ) (k : ℤ) : bits n k = if 0 ≤ k ∧ k < 2 ^ n then ((2 : ℝ≥0∞) ^ n)⁻¹ else 0 := by
  have e : 2 ^ n - 1 + 1 = 2 ^ n := Nat.sub_add_cancel Nat.one_le_two_pow
  have e' : ((2 ^ n - 1 : ℕ) : ℤ) + 1 = 2 ^ n := by exact_mod_cast e
  rw [← mean_ind_eq, bits, mean_interval, e, e']
  split_ifs with h
  · rw [Finset.sum_eq_single_of_mem k (Finset.mem_Ico.2 h) fun x _ ne => by simp [ind, ne]]
    simp [ind]
  · rw [Finset.sum_eq_zero fun x hx => by
      have : x ≠ k := fun c => h (c ▸ Finset.mem_Ico.1 hx)
      simp [ind, this], ENNReal.zero_div]

theorem map_floor (a b : ℝ) (n : ℕ) (hb : b = a + 2 ^ n / 2 ^ 80) :
    (even a b).map (fun x => ⌊2 ^ 80 * (x - a)⌋) = (bits n).toMeasure := Measure.ext_of_singleton fun k => by
  have m : Measurable fun x : ℝ => ⌊2 ^ 80 * (x - a)⌋ := Measurable.floor (by fun_prop)
  have e : (fun x : ℝ => ⌊2 ^ 80 * (x - a)⌋) ⁻¹' {k} = Set.Ico (a + k / 2 ^ 80) (a + (k + 1) / 2 ^ 80) := by
    ext x
    rw [Set.mem_preimage, Set.mem_singleton_iff, Int.floor_eq_iff, Set.mem_Ico, ← le_sub_iff_add_le', ← sub_lt_iff_lt_add' (a := x),
      div_le_iff₀' (by positivity), lt_div_iff₀' (by positivity)]
  rw [Measure.map_apply m (measurableSet_singleton k), PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton k), bits_apply, e,
    even, cond_apply measurableSet_Ico, hb]
  split_ifs with h
  · have h0 : (0 : ℝ) ≤ k := by exact_mod_cast h.1
    have h1 : (k + 1 : ℝ) ≤ 2 ^ n := by exact_mod_cast h.2
    rw [Set.inter_eq_right.2 (Set.Ico_subset_Ico (le_add_of_nonneg_right (by positivity)) (by gcongr)), Real.volume_Ico,
      Real.volume_Ico, ← ENNReal.ofReal_inv_of_pos (by simp), ← ENNReal.ofReal_mul (by simp; positivity),
      show (a + 2 ^ n / 2 ^ 80 - a)⁻¹ * (a + (k + 1) / 2 ^ 80 - (a + k / 2 ^ 80)) = ((2 : ℝ) ^ n)⁻¹ by field_simp; ring,
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  · rw [Set.disjoint_iff_inter_eq_empty.1 (Set.disjoint_left.2 fun x p q => h ⟨?_, ?_⟩), measure_empty, mul_zero]
    · have : (0 : ℝ) < (k + 1) / 2 ^ 80 := by linarith [p.1, q.2]
      have : (0 : ℝ) < k + 1 := (div_pos_iff_of_pos_right (by positivity)).1 this
      exact Int.lt_add_one_iff.1 (by exact_mod_cast this)
    · have : (k : ℝ) / 2 ^ 80 < 2 ^ n / 2 ^ 80 := by linarith [p.2, q.1]
      exact_mod_cast (div_lt_div_iff_of_pos_right (by positivity)).1 this

/-- The three words. -/
def wordsOf_scorecoins (x : (ℝ × ℝ) × ℝ) : ℤ × ℤ × ℤ := (⌊2 ^ 80 * (x.1.1 - -2⁻¹ ^ 11)⌋, ⌊2 ^ 80 * (x.1.2 - -2⁻¹ ^ 11)⌋, ⌊2 ^ 80 * (x.2 - 0)⌋)

theorem measurable_wordsOf : Measurable wordsOf_scorecoins :=
  (Measurable.floor (by fun_prop)).prodMk ((Measurable.floor (by fun_prop)).prodMk (Measurable.floor (by fun_prop)))

theorem lintegral_floor (a b : ℝ) (n : ℕ) (hb : b = a + 2 ^ n / 2 ^ 80) (g : ℤ → ℝ≥0∞) :
    ∫⁻ x, g ⌊2 ^ 80 * (x - a)⌋ ∂even a b = mean (bits n) g := by
  rw [← lintegral_toMeasure, ← map_floor a b n hb, lintegral_map Measurable.of_discrete (Measurable.floor (by fun_prop))]

theorem words_law (s : Set (ℤ × ℤ × ℤ)) :
    (do pure (← bits 70, ← bits 70, ← bits 80) : PMF (ℤ × ℤ × ℤ)).toOuterMeasure s = coins (wordsOf_scorecoins ⁻¹' s) := by
  have m : Measurable fun x => s.indicator (1 : ℤ × ℤ × ℤ → ℝ≥0∞) (wordsOf_scorecoins x) :=
    (Measurable.of_discrete (f := s.indicator (1 : ℤ × ℤ × ℤ → ℝ≥0∞))).comp measurable_wordsOf
  rw [← PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.of_discrete, ← lintegral_indicator_one MeasurableSet.of_discrete,
    lintegral_toMeasure, ← lintegral_indicator_one (measurable_wordsOf MeasurableSet.of_discrete)]
  refine Eq.trans ?_ (lintegral_prod _ m.aemeasurable).symm
  rw [lintegral_prod _ m.lintegral_prod_right'.aemeasurable]
  simp only [mean_bind', mean_pure', wordsOf_scorecoins]
  rw [← lintegral_floor (-2⁻¹ ^ 11) (2⁻¹ ^ 11) 70 (by norm_num)]
  refine lintegral_congr fun a => ?_
  rw [← lintegral_floor (-2⁻¹ ^ 11) (2⁻¹ ^ 11) 70 (by norm_num)]
  exact lintegral_congr fun b => (lintegral_floor 0 1 80 (by norm_num) _).symm

theorem given_map_apply {α β : Type} {p : PMF α} {test : α → Prop} (h : p.toOuterMeasure {x | test x} ≠ 0) (f : α → β) (n : β) :
    (given p test).map f n = p.toOuterMeasure ({x | f x = n} ∩ {x | test x}) * (p.toOuterMeasure {x | test x})⁻¹ := by
  rw [PMF.map_apply, PMF.toOuterMeasure_apply p (_ ∩ _), ← ENNReal.tsum_mul_right]
  refine tsum_congr fun x => ?_
  rw [given_apply h]
  by_cases a : f x = n <;> by_cases b : test x <;> simp [a, b, Ne.symm, eq_comm]

/-- The coins lie in their ranges. -/
def InRange (x : (ℝ × ℝ) × ℝ) : Prop :=
  x.1.1 ∈ Set.Ico (-2⁻¹ ^ 11 : ℝ) (2⁻¹ ^ 11) ∧ x.1.2 ∈ Set.Ico (-2⁻¹ ^ 11 : ℝ) (2⁻¹ ^ 11) ∧ x.2 ∈ Set.Ico (0 : ℝ) 1

theorem ae_inRange : ∀ᵐ x ∂coins, InRange x := by
  have a : ∀ u v : ℝ, ∀ᵐ x ∂even u v, x ∈ Set.Ico u v := fun u v => ae_cond_mem measurableSet_Ico
  have f := (measurePreserving_fst (μ := (even (-2⁻¹ ^ 11) (2⁻¹ ^ 11)).prod (even (-2⁻¹ ^ 11) (2⁻¹ ^ 11))) (ν := even 0 1))
  exact ((measurePreserving_fst.comp f).quasiMeasurePreserving.ae (a _ _)).and
    (((measurePreserving_snd.comp f).quasiMeasurePreserving.ae (a _ _)).and (measurePreserving_snd.quasiMeasurePreserving.ae (a _ _)))

theorem lt_toGrid {y w : ℝ} (hw : w ∈ Set.Ico (0 : ℝ) 1) (k : ℤ) : k < toGrid y w ↔ w < rise (y - k) := by
  have a := Int.floor_le y; have b := Int.lt_floor_add_one y
  rw [toGrid, rise, clamp]
  rcases lt_trichotomy ⌊y⌋ k with c | c | c
  · have : (⌊y⌋ + 1 : ℝ) ≤ k := by exact_mod_cast c
    rw [min_eq_left (by linarith), max_eq_right (by linarith), up_zero]
    exact ⟨fun h => by split_ifs at h <;> omega, fun h => absurd hw.1 h.not_ge⟩
  · subst c
    rw [min_eq_left (by linarith), max_eq_left (by linarith), Int.self_sub_floor]
    split_ifs with h <;> simp [h]
  · have : (k + 1 : ℝ) ≤ ⌊y⌋ := by exact_mod_cast c
    rw [min_eq_right (by linarith), max_eq_left zero_le_one, up_one]
    exact ⟨fun _ => hw.2, fun _ => by split_ifs <;> omega⟩

theorem toGrid_lt {y w : ℝ} (hw : w ∈ Set.Ico (0 : ℝ) 1) (k : ℤ) : toGrid y w < k ↔ 1 - w ≤ fall (k - y) := by
  rw [← Int.le_sub_one_iff, ← not_lt, lt_toGrid hw, not_lt, fall, sub_le_sub_iff_left]
  push_cast; rw [show y - (k - 1) = 1 - (k - y) by ring]

theorem lintegral_window {V : ℝ → ℝ} (h : Monotone V) (h0 : ∀ u, 0 ≤ V u) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (c : ℝ) :
    ∫⁻ x, .ofReal (V (c + σ * x)) ∂even (-2⁻¹ ^ 11) (2⁻¹ ^ 11) = .ofReal (window V (c + 2⁻¹ ^ 11)) := by
  have le : (-2⁻¹ ^ 11 : ℝ) ≤ 2⁻¹ ^ 11 := by norm_num
  have i : IntervalIntegrable (fun x => V (c + σ * x)) volume (-2⁻¹ ^ 11) (2⁻¹ ^ 11) := by
    rcases hσ with rfl | rfl
    · exact (show Monotone fun x => V (c + 1 * x) from fun _ _ k => h (by linarith)).intervalIntegrable
    · exact (show Antitone fun x => V (c + -1 * x) from fun _ _ k => h (by linarith)).intervalIntegrable
  have e : ∫ x in (-2⁻¹ ^ 11 : ℝ)..2⁻¹ ^ 11, V (c + σ * x) = ∫ u in c + 2⁻¹ ^ 11 - 2⁻¹ ^ 10..c + 2⁻¹ ^ 11, V u := by
    rcases hσ with rfl | rfl
    · simp only [one_mul, intervalIntegral.integral_comp_add_left]; congr 1; ring
    · simp only [neg_one_mul, ← sub_eq_add_neg, intervalIntegral.integral_comp_sub_left]; congr 1 <;> ring
  rw [even, ProbabilityTheory.cond, lintegral_smul_measure, ← ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ico_of_le le).1 i) (.of_forall fun _ => h0 _), integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le le, e, Real.volume_Ico, ← ENNReal.ofReal_inv_of_pos (by norm_num), smul_eq_mul,
    ← ENNReal.ofReal_mul (by norm_num), window]
  congr 2; norm_num

theorem tail_measure {V : ℝ → ℝ} (h : Ramp V) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (c : ℝ) {s : Set ((ℝ × ℝ) × ℝ)} (hs : MeasurableSet s)
    (hw : ∀ x, even 0 1 (Prod.mk x ⁻¹' s) = .ofReal (V (c + σ * x.1 + σ * x.2))) : coins.real s = tailOf V (c + 2⁻¹ ^ 10) := by
  have m : Measurable fun x : ℝ × ℝ => ENNReal.ofReal (V (c + σ * x.1 + σ * x.2)) :=
    (h.mono.measurable.comp (by fun_prop)).ennreal_ofReal
  rw [measureReal_def, coins, Measure.prod_apply hs]
  simp only [hw]
  rw [lintegral_prod _ m.aemeasurable]
  simp only [lintegral_window h.mono h.nonneg hσ, add_right_comm c _ (2⁻¹ ^ 11)]
  rw [lintegral_window (window_mono h.mono) (window_nonneg h.nonneg) hσ, ENNReal.toReal_ofReal (window_nonneg (window_nonneg h.nonneg) _), tailOf]
  congr 1; ring

theorem even_unit (s : Set ℝ) : even 0 1 s = volume (Set.Ico 0 1 ∩ s) := by
  rw [even, cond_apply measurableSet_Ico]; simp

theorem above (θ : ℝ) (k : ℤ) : coins.real {x | k < score θ x} = tailOf rise (θ / delta - offset - k + 2⁻¹ ^ 10) := by
  refine tail_measure ramp_rise (.inl rfl) _ (measurable_score_right θ (MeasurableSet.of_discrete (s := {n | k < n}))) fun x => ?_
  have m := rise_mem (θ / delta - offset - k + 1 * x.1 + 1 * x.2)
  rw [even_unit, show Set.Ico 0 1 ∩ Prod.mk x ⁻¹' {x | k < score θ x} = Set.Ico 0 (rise (θ / delta - offset - k + 1 * x.1 + 1 * x.2))
    from Set.ext fun w => ?_, Real.volume_Ico, sub_zero]
  have e : θ / delta + nu x - k = θ / delta - offset - k + 1 * x.1 + 1 * x.2 := by unfold nu; ring
  exact ⟨fun ⟨a, b⟩ => ⟨a.1, e ▸ (lt_toGrid a k).1 b⟩, fun ⟨a, b⟩ => ⟨⟨a, b.trans_le m.2⟩, (lt_toGrid ⟨a, b.trans_le m.2⟩ k).2 (e ▸ b)⟩⟩

theorem below (θ : ℝ) (k : ℤ) : coins.real {x | score θ x < k} = tailOf fall (k - (θ / delta - offset) + 2⁻¹ ^ 10) := by
  refine tail_measure ramp_fall (.inr rfl) _ (measurable_score_right θ (MeasurableSet.of_discrete (s := {n | n < k}))) fun x => ?_
  have m : fall (k - (θ / delta - offset) + -1 * x.1 + -1 * x.2) ≤ 1 := sub_le_self _ (rise_mem _).1
  rw [even_unit, show Set.Ico 0 1 ∩ Prod.mk x ⁻¹' {x | score θ x < k} =
    Set.Ico (1 - fall (k - (θ / delta - offset) + -1 * x.1 + -1 * x.2)) 1 from Set.ext fun w => ?_, Real.volume_Ico, sub_sub_cancel]
  have e : k - (θ / delta + nu x) = k - (θ / delta - offset) + -1 * x.1 + -1 * x.2 := by unfold nu; ring
  exact ⟨fun ⟨a, b⟩ => ⟨by linarith [e ▸ (toGrid_lt a k).1 b], a.2⟩,
    fun ⟨a, b⟩ => ⟨⟨by linarith, b⟩, (toGrid_lt ⟨by linarith, b⟩ k).2 (by rw [e]; linarith)⟩⟩

/-- The score of the program lies between two exact scores. -/
theorem sandwich {X : ℤ} {θ : ℝ} (h : |X / 2 ^ 80 - θ / delta| ≤ 2⁻¹ ^ 57) (x : (ℝ × ℝ) × ℝ) :
    score (θ - delta * slip) x ≤ Squares.scored X (wordsOf_scorecoins x).1 (wordsOf_scorecoins x).2.1 (wordsOf_scorecoins x).2.2 ∧
      Squares.scored X (wordsOf_scorecoins x).1 (wordsOf_scorecoins x).2.1 (wordsOf_scorecoins x).2.2 ≤ score (θ + delta * slip) x := by
  set Y := X + (wordsOf_scorecoins x).1 + (wordsOf_scorecoins x).2.1 - 2 ^ 70 - round (2 ^ 80 * offset) with hY
  set y : ℝ := Y / 2 ^ 80 with hy
  have d := delta_pos
  have near : |y - (θ / delta + nu x.1)| ≤ 2⁻¹ ^ 57 + 3 / 2 ^ 80 := by
    have a := Int.floor_le (2 ^ 80 * (x.1.1 - -2⁻¹ ^ 11)); have a' := Int.lt_floor_add_one (2 ^ 80 * (x.1.1 - -2⁻¹ ^ 11))
    have b := Int.floor_le (2 ^ 80 * (x.1.2 - -2⁻¹ ^ 11)); have b' := Int.lt_floor_add_one (2 ^ 80 * (x.1.2 - -2⁻¹ ^ 11))
    have c := abs_le.1 (abs_sub_round (2 ^ 80 * offset)); have e := abs_le.1 h
    have v : y = X / 2 ^ 80 + (⌊2 ^ 80 * (x.1.1 - -2⁻¹ ^ 11)⌋ + ⌊2 ^ 80 * (x.1.2 - -2⁻¹ ^ 11)⌋ - 2 ^ 70 - round (2 ^ 80 * offset)) / 2 ^ 80 := by
      rw [hy, hY, wordsOf_scorecoins]; push_cast; ring
    have k : |(⌊2 ^ 80 * (x.1.1 - -2⁻¹ ^ 11)⌋ + ⌊2 ^ 80 * (x.1.2 - -2⁻¹ ^ 11)⌋ - 2 ^ 70 - round (2 ^ 80 * offset)) / 2 ^ 80 - nu x.1| ≤
        3 / 2 ^ 80 := by
      have z : (2 ^ 80 : ℝ) * 2⁻¹ ^ 11 = 2 ^ 69 := by norm_num
      rw [div_sub' (by positivity), abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ 80 by positivity), nu]
      refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) (by positivity) <;> linarith
    have k := abs_le.1 k
    rw [v, abs_le]; constructor <;> linarith
  have fl : ⌊y⌋ = Y / 2 ^ 80 := by
    rw [hy, show (2 ^ 80 : ℝ) = (2 ^ 80 : ℕ) by norm_cast, Int.floor_div_natCast, Int.floor_intCast]; norm_cast
  have fr : Int.fract y = (Y % 2 ^ 80 : ℤ) / 2 ^ 80 := by
    rw [Int.fract, fl, hy, Int.emod_def]; generalize Y / 2 ^ 80 = Q; push_cast; ring
  obtain ⟨u, l⟩ := horner_ups (Int.emod_nonneg Y (by norm_num)) (Int.emod_lt_of_pos Y (by norm_num)).le
  rw [← fr] at u l
  have sc : Squares.scored X (wordsOf_scorecoins x).1 (wordsOf_scorecoins x).2.1 (wordsOf_scorecoins x).2.2 =
      ⌊y⌋ + if 2 ^ 80 * x.2 < (Squares.horner Squares.ups (Y % 2 ^ 80) 80 : ℤ) then 1 else 0 := by
    rw [fl]; simp only [Squares.scored, ← hY]; simp only [wordsOf_scorecoins, sub_zero, Int.floor_lt]
  have n := abs_le.1 near
  rw [sc, score, score, sub_div, add_div, mul_div_cancel_left₀ _ d.ne']
  constructor
  · refine (toGrid_mono x.2 (show _ ≤ y - 32 / 2 ^ 80 by unfold slip; norm_num at n ⊢; linarith)).trans ?_
    rcases (Int.floor_mono (show y - 32 / 2 ^ 80 ≤ y by norm_num)).eq_or_lt with e | e
    · have f : Int.fract (y - 32 / 2 ^ 80) = Int.fract y - 32 / 2 ^ 80 := by rw [Int.fract, e, Int.fract]; ring
      have f0 := Int.fract_nonneg (y - 32 / 2 ^ 80)
      have s : up (Int.fract y - 32 / 2 ^ 80) ≤ up (Int.fract y) - 19 / 2 ^ 80 := by
        have p := expm1_pos; have q := exp_delta_le; have r := add_one_le_exp (-delta); have dm := delta_mem
        have e1 : exp delta * exp (-delta) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
        have e2 : exp delta - 1 ≤ 1.003 * delta := by nlinarith [exp_pos delta]
        have e3 := add_one_le_exp (delta * (32 / 2 ^ 80))
        have e4 : 1 ≤ exp (delta * (Int.fract y - 32 / 2 ^ 80)) := one_le_exp (mul_nonneg d.le (f ▸ f0))
        have e5 : exp (delta * Int.fract y) = exp (delta * (Int.fract y - 32 / 2 ^ 80)) * exp (delta * (32 / 2 ^ 80)) := by
          rw [← exp_add]; congr 1; ring
        rw [up, up, le_sub_iff_add_le, div_add' _ _ _ p.ne', div_le_div_iff_of_pos_right p, e5]
        nlinarith [mul_le_mul_of_nonneg_left e3 (zero_le_one.trans e4), mul_pos d (show (0 : ℝ) < 32 / 2 ^ 80 by positivity)]
      simp only [toGrid, e, f]
      split_ifs with a b
      exacts [le_rfl, absurd (by linarith [show (2 ^ 80 : ℝ) * (19 / 2 ^ 80) = 19 by norm_num]) b, by omega, le_rfl]
    · simp only [toGrid]; split_ifs <;> omega
  · refine le_trans ?_ (toGrid_mono x.2 (show y ≤ _ by unfold slip; norm_num at n ⊢; linarith))
    simp only [toGrid]
    split_ifs with a b
    exacts [le_rfl, absurd (lt_of_mul_lt_mul_left (a.trans_le u) (by positivity)) b, by omega, le_rfl]

end Pingo.Scores.Fixed
