import Ml87.Glaze.Centred.Game.Proof.Fixed.DirectionMove
import Ml87.Glaze.Centred.Game.Proof.Fixed.DirectionWords
-- A copy of `Glaze.Centred.Game.Proof.Fixed.DirectionPart` at the constants of ML-DSA-87.
/-! # A unit vector behind the words of the direction -/
noncomputable section
namespace Glaze.Game.Fixed
open Common hiding Vec
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal

namespace Dir
section cells
variable {X ι : Type} [MeasurableSpace X] [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] {μ : Measure X} {w : X → ι}
  {p : PMF ι} {k : ℝ≥0∞} {S : Set ι}
theorem mean_cells (m : Measurable w) (h : ∀ i, p i ≤ k * μ (w ⁻¹' {i})) (s : p.support ⊆ S) {G : Set X} (hG : MeasurableSet G) :
    mean p (fun i => μ[G | w ⁻¹' {i}]) ≤ k * μ (w ⁻¹' S ∩ G) := by
  rw [← sum_cells μ m ((m (to_countable S).measurableSet).inter hG), ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ?_
  by_cases hi : i ∈ p.support
  · beta_reduce
    rw [cond_apply' hG, ← inter_assoc, ← preimage_inter, inter_eq_left.2 (singleton_subset_iff.2 (s hi)), ← mul_assoc]
    refine mul_le_mul_left ((mul_le_mul_left (h i) _).trans ?_) _
    rw [mul_assoc]; exact mul_le_of_le_one_right' (ENNReal.mul_inv_le_one _)
  · simp [not_not.1 hi]
theorem event_cells (m : Measurable w) (h : ∀ i, p i ≤ k * μ (w ⁻¹' {i})) (s : p.support ⊆ S) (B : Set ι) :
    p.toOuterMeasure B ≤ k * μ (w ⁻¹' (S ∩ B)) := by
  rw [← sum_cells μ m (m (to_countable (S ∩ B)).measurableSet), ← ENNReal.tsum_mul_left, PMF.toOuterMeasure_apply]
  refine ENNReal.tsum_le_tsum fun i => ?_
  by_cases hi : i ∈ p.support ∧ i ∈ B
  · rw [← preimage_inter, inter_eq_left.2 (singleton_subset_iff.2 (mem_inter (s hi.1) hi.2)), indicator_of_mem hi.2]; exact h i
  · rcases not_and_or.1 hi with c | c
    · exact (indicator_le_self _ _ i).trans (by simp [not_not.1 c])
    · simp [c]
end cells

theorem le_two_rpow {x r : ℝ} (n : ℕ) (k : ℤ) (hn : n ≠ 0) (e : r * n = k) (h : x ^ n ≤ 2 ^ k) : x ≤ 2 ^ r :=
  le_of_pow_le_pow_left₀ hn (by positivity) (by rwa [← rpow_natCast (2 ^ r), ← rpow_mul zero_le_two, e, rpow_intCast])
theorem two_rpow_le {x r : ℝ} (n : ℕ) (k : ℤ) (hn : n ≠ 0) (e : r * n = k) (hx : 0 ≤ x) (h : 2 ^ k ≤ x ^ n) : 2 ^ r ≤ x :=
  le_of_pow_le_pow_left₀ hn hx (by rwa [← rpow_natCast (2 ^ r), ← rpow_mul zero_le_two, e, rpow_intCast])
set_option exponentiation.threshold 1100 in
theorem figures : exp (257.01 * 2⁻¹ ^ 95) * (2 ^ (-209.5 : ℝ) + 2⁻¹ ^ 212) ≤ 1.7 * 2⁻¹ ^ 210 ∧
    (1.7 * 2⁻¹ ^ 210 : ℝ) ≤ 2 ^ (-209.2 : ℝ) ∧ (300 * 2⁻¹ ^ 95 : ℝ) ≤ 2 ^ (-86.7 : ℝ) ∧ (180 * 2⁻¹ ^ 75 : ℝ) ≤ 2 ^ (-67.5 : ℝ) := by
  refine ⟨?_, le_two_rpow 5 (-1046) (by norm_num) (by norm_num) (by norm_num),
    le_two_rpow 10 (-867) (by norm_num) (by norm_num) (by norm_num), le_two_rpow 2 (-135) (by norm_num) (by norm_num) (by norm_num)⟩
  have a : (2 : ℝ) ^ (-209.5 : ℝ) ≤ 1.42 * 2⁻¹ ^ 210 :=
    two_rpow_le 2 (-419) (by norm_num) (by norm_num) (by positivity) (by norm_num)
  have b : exp (257.01 * 2⁻¹ ^ 95) ≤ 1.01 :=
    (exp_bound_div_one_sub_of_interval (by positivity) (by norm_num)).trans (by norm_num)
  exact (mul_le_mul b (add_le_add_left a _) (by positivity) (by norm_num)).trans (by norm_num)
end Dir

open Dir in
theorem directionPart_of (hN : NormalCells) (hS : ShortRare) (hD : DeepRare) (hs : Swaps) (h2 : Second) : DirectionPart := by
  classical
  intro dir hdir
  obtain ⟨W, mW, cW, hW⟩ := hN
  replace hW := fun z => (hW z).1
  obtain ⟨f₁, f₂, f₃, f₄⟩ := figures
  have mw := measurable_wordsOf mW
  set γ := stdGaussian (Vec 257)
  set w := wordsOf W
  let f x := if Long (w x) then dir (w x) else dirn x
  have mf : Measurable f :=
    .ite (mw (to_countable {z | Long z}).measurableSet) ((measurable_of_countable dir).comp mw) measurable_dirn
  have close (x) (h : Long (w x)) : ‖dir (w x) - dirn x‖ ≤ 1.001 * 2⁻¹ ^ 75 := by
    have := norm_sub_le_norm_sub_add_norm_sub (dir (w x)) (directionAt (w x)) (dirn x)
    rw [norm_sub_rev (directionAt _)] at this
    linarith [hdir _ h, (near_of_long hW h).2]
  have hf (x) : ‖f x - dirn x‖ ≤ 1.001 * 2⁻¹ ^ 75 := by
    simp only [f]; split_ifs with h
    exacts [close x h, by rw [sub_self, norm_zero]; positivity]
  obtain ⟨Ψ, mΨ, hΨ, c⟩ := moves hs mf hf
  obtain ⟨g, mg, hg, moment⟩ := density hD h2 (measurable_region mf) mΨ (fun _ h => h.1) c
  have mΦ := measurable_dirn.comp mΨ
  let good z := Long z ∧ Deep (rnd (dir z))
  have inside (x) (h : good (w x)) : f x = dir (w x) ∧ x ∈ region f := by
    have : f x = dir (w x) := if_pos h.1
    exact ⟨this, (near_of_kept hW h.1.1).2, this ▸ h.2⟩
  have mass (z) : words z ≤ .ofReal (exp (257.01 * 2⁻¹ ^ 95)) * γ (w ⁻¹' {z}) := cell_mass mW cW z ▸ words_le z
  have bad : words.toOuterMeasure {z | ¬ good z} ≤ .ofReal (1.7 * 2⁻¹ ^ 210) := by
    have s : w ⁻¹' ({z | ∀ t, (z t).Kept} ∩ {z | ¬ good z}) ⊆ {x | ‖x‖ < 6.0001} ∪ dirn ⁻¹' shallow := fun x hx => by
      by_cases l : Long (w x)
      · exact .inr ⟨_, fun d => hx.2 ⟨l, d⟩, fun t => (near_rnd (close x l) t).trans (by norm_num)⟩
      · exact .inl (short_of_kept hW hx.1 l)
    refine (event_cells mw mass (fun z hz => kept_of_mem hz) _).trans ((mul_le_mul_right ((measure_mono s).trans
      ((measure_union_le _ _).trans (add_le_add hS (shallow_rare hD)))) _).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal f₁
  have pass := pass_ge words (by positivity) bad
  have pass0 : words.toOuterMeasure {z | good z} ≠ 0 := (lt_of_lt_of_le (ENNReal.ofReal_pos.2 (by norm_num)) pass).ne'
  have mass' (z) : given words good z ≤ .ofReal (exp (257.02 * 2⁻¹ ^ 95)) * γ (w ⁻¹' {z}) := by
    refine (((ratioLe_given_of_le pass).mono (inv_le_exp (by positivity) (by norm_num))) z).trans
      ((mul_le_mul_right (mass z) _).trans ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (exp_le_exp.2 (by norm_num))) _
  refine ⟨good, fun z => γ[|w ⁻¹' {z}].map (dirn ∘ Ψ), fun u => .ofReal (exp (257.02 * 2⁻¹ ^ 95)) * g u,
    bad.trans (ENNReal.ofReal_le_ofReal f₂), ⟨fun z => ?_, mg.const_mul _, fun t ht => ?_⟩, ?_, fun z _ hz => ⟨hz.1, ?_⟩⟩
  · have : IsProbabilityMeasure γ[|w ⁻¹' {z}] := cond_isProbabilityMeasure (by rw [cell_mass mW cW]; simp)
    exact (Measure.isProbabilityMeasure_map_iff mΦ.aemeasurable).2 inferInstance
  · simp only [Measure.map_apply mΦ ht]
    rw [lintegral_const_mul _ mg]
    refine (mean_cells mw mass' (fun z hz => given_passes pass0 hz) (mΦ ht)).trans (mul_le_mul_right (le_trans ?_ (hg t ht)) _)
    exact measure_mono (inter_subset_inter_left _ fun x hx => (inside x hx).2)
  · simp only [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 16384)]
    rw [lintegral_const_mul _ (mg.pow_const _), ENNReal.ofReal_rpow_of_pos (exp_pos _), ← exp_mul]
    refine (mul_le_mul_right moment _).trans ?_
    rw [← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
    exact ENNReal.ofReal_le_ofReal (exp_le_exp.2 (by linarith))
  · have ms : MeasurableSet {u : Vec 257 | ‖u‖ = 1 ∧ rnd u = rnd (dir z) ∧ ‖u - directionAt z‖ ≤ 2 ^ (-67.5 : ℝ)} :=
      (measurableSet_eq_fun measurable_norm measurable_const).inter
        ((measurable_rnd (measurableSet_singleton _)).inter (measurableSet_le (measurable_id.sub_const _).norm measurable_const))
    refine ((ae_map_iff mΦ.aemeasurable ms).2 (ae_cond_of_forall_mem (mw (measurableSet_singleton z)) fun x hx => ?_)).mono
      fun u h => ⟨h.1, congrFun h.2.1, h.2.2⟩
    obtain rfl : w x = z := hx
    obtain ⟨e, r⟩ := inside x hz
    obtain ⟨a, b, d⟩ := hΨ x r
    refine ⟨norm_dirn a, e ▸ b, (norm_sub_le_norm_sub_add_norm_sub _ (dirn x) _).trans ?_⟩
    exact (add_le_add d (near_of_long hW hz.1).2).trans (le_trans (by norm_num) f₄)

end Glaze.Game.Fixed
