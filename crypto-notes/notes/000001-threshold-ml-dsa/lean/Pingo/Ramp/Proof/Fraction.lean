import Pingo.Ramp.Statement.Embeds
import Pingo.Game.Ramp.Continuous
import Common.Ladder.Proof.Convolve
/-! A uniform real fraction, rounded to the grid, gives a uniform fraction on the grid. -/
noncomputable section
namespace Pingo.Ramp.Proof
open Classical Finset MeasureTheory Common Common.Gauss JointTest Game.Ramp
open scoped ENNReal

/-- An integral over the line, cut into intervals of length one. -/
theorem lintegral_line {h : ℝ → ℝ≥0∞} (hm : Measurable h) (a : ℝ) : ∫⁻ x, h x = ∫⁻ x in Set.Ico a (a + 1), ∑' k : ℤ, h (x + k) := by
  have m (k : ℤ) : Measurable fun x : ℝ => h (x + k) := hm.comp (measurable_add_const _)
  rw [lintegral_tsum fun k => (m k).aemeasurable, ← setLIntegral_univ, ← iUnion_Ico_add_intCast a,
    lintegral_iUnion (fun _ => measurableSet_Ico) (Set.pairwise_disjoint_Ico_add_intCast a)]
  refine tsum_congr fun k => ?_
  rw [← (measurePreserving_add_right volume (k : ℝ)).setLIntegral_comp_preimage measurableSet_Ico hm, Set.preimage_add_const_Ico]
  congr 3 <;> ring
theorem lintegral_gauss {g : ℝ} (hg : g ≠ 0) (x : ℤ) : ∫⁻ u, gauss g u x = 1 := by
  rw [lintegral_line (measurable_gauss hg x) 0, lintegral_congr (g := fun _ => 1) fun u => ?_]
  · simp
  · simp only [gauss_add_int hg]
    exact ((Equiv.subLeft x).tsum_eq (gauss g u)).trans (PMF.tsum_coe _)
theorem lintegral_class {g : ℝ} (hg : g ≠ 0) (c : ℝ) (x : ℤ) :
    ∫⁻ f in Set.Ico (-1 / 2 : ℝ) (1 / 2), ∑' k : ℤ, gauss g (1024 * f + c) (k * 1024 + x) = 1024⁻¹ := by
  have m : Measurable fun u => gauss g (u + c) x := (measurable_gauss hg x).comp (measurable_add_const c)
  have e (f : ℝ) : ∑' k : ℤ, gauss g (1024 * f + c) (k * 1024 + x) = ∑' k : ℤ, gauss g (1024 * (f + k) + c) x := by
    rw [← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun k => ?_
    rw [show 1024 * (f + k) + c = 1024 * f + c + (k * 1024 : ℤ) by push_cast; ring, gauss_add_int hg]
    exact congrArg _ (by simp; ring)
  have := lintegral_line (h := fun f => gauss g (1024 * f + c) x) (m.comp (measurable_const_mul _)) (-1 / 2)
  rw [show (-1 / 2 + 1 : ℝ) = 1 / 2 by norm_num] at this
  rw [lintegral_congr e, ← this, ← lintegral_map m (measurable_const_mul _), Real.map_volume_mul_left (by norm_num),
    lintegral_smul_measure, lintegral_add_right_eq_self (fun u => gauss g u x), lintegral_gauss hg, smul_eq_mul, mul_one,
    abs_of_pos (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
theorem mass_class (p : PMF ℤ) (t r : ℤ) :
    p.map (fun z => (z + t) % 1024) r = ∑ j : Fin 1024, ind ((j : ℤ) = r) * ∑' k : ℤ, p (k * 1024 + (j - t)) := by
  rw [← mean_ind_eq, mean_map, mean, ← ((Int.divModEquiv 1024).symm.trans (Equiv.subRight t)).tsum_eq, ENNReal.tsum_prod',
    ENNReal.tsum_comm, tsum_fintype]
  refine sum_congr rfl fun j _ => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  have e : ((Int.divModEquiv 1024).symm.trans (Equiv.subRight t)) (k, j) = k * 1024 + (j - t) := (add_sub_assoc ..)
  rw [e, mul_comm, show (k * 1024 + (j - t) + t) % 1024 = j by omega]
theorem measurable_class {g : ℝ} (hg : g ≠ 0) (c : ℝ) (t r : ℤ) :
    Measurable fun f : ℝ => (gauss g (1024 * f + c)).map (fun z => (z + t) % 1024) r := by
  simp only [mass_class]
  exact Finset.measurable_sum _ fun j _ => (Measurable.tsum fun k => (measurable_gauss hg _).comp (by fun_prop)).const_mul _
theorem fraction_one {g : ℝ} (hg : g ≠ 0) (c : ℝ) (t r : ℤ) :
    ∫⁻ f in Set.Ico (-1 / 2 : ℝ) (1 / 2), (gauss g (1024 * f + c)).map (fun z => (z + t) % 1024) r = interval 0 1023 r := by
  have m (x : ℤ) : Measurable fun f : ℝ => ∑' k : ℤ, gauss g (1024 * f + c) (k * 1024 + x) :=
    Measurable.tsum fun k => (measurable_gauss hg _).comp (by fun_prop)
  simp only [mass_class]
  rw [lintegral_finsetSum _ fun j _ => (m _).const_mul _, ← mean_ind_eq, interval, mean_map', mean_unif, ENNReal.div_eq_inv_mul, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [lintegral_const_mul _ (m _), lintegral_class hg, zero_add, Fintype.card_fin, mul_comm]
  norm_num

theorem indep₂_map (p1 p2) (g1 : _ → ℤ → ℤ) (g2 : _ → ℤ → ℤ) (Ψ : Pair → ℝ≥0∞) :
    mean (indep₂ p1 p2) (fun z => Ψ (fun i => g1 i (z.1 i), fun i => g2 i (z.2 i))) =
      mean (indep₂ (fun i => (p1 i).map (g1 i)) fun i => (p2 i).map (g2 i)) Ψ := by
  rw [mean_indep₂, mean_indep₂, Ladder.each_map, Ladder.each_map]
  simp only [mean_map]
theorem fraction_flat {σ : ℝ × ℝ} (h1 : σ.1 ≠ 0) (h2 : σ.2 ≠ 0) (u : RealPair) (t : Pair) (Ψ : Pair → ℝ≥0∞) :
    ∫⁻ f : RealPair, mean (around σ ((1024 : ℝ) • f + u)) (fun z => Ψ (frac (z + t))) ∂(cube 5).prod (cube 6) = mean fractions Ψ := by
  have : IsProbabilityMeasure (volume.restrict (Set.Ico (-1 / 2 : ℝ) (1 / 2))) := ⟨by simp; norm_num⟩
  have m {n : ℕ} {s : ℝ} (hs : s ≠ 0) (c : Fin n → ℝ) (t r : Fin n → ℤ) :
      Measurable fun f : Fin n → ℝ => ∏ i, (gauss s (1024 * f i + c i)).map (fun z => (z + t i) % 1024) (r i) :=
    Finset.measurable_prod _ fun i _ => (measurable_class hs _ _ _).comp (measurable_pi_apply i)
  have e (f : RealPair) : mean (around σ ((1024 : ℝ) • f + u)) (fun z => Ψ (frac (z + t))) = ∑' r : Pair,
      (∏ i, (gauss σ.1 (1024 * f.1 i + u.1 i)).map (fun z => (z + t.1 i) % 1024) (r.1 i)) *
        (∏ i, (gauss σ.2 (1024 * f.2 i + u.2 i)).map (fun z => (z + t.2 i) % 1024) (r.2 i)) * Ψ r := by
    refine (indep₂_map _ _ (fun i z => (z + t.1 i) % 1024) (fun i z => (z + t.2 i) % 1024) Ψ).trans ?_
    simp only [mean, indep₂_apply]; rfl
  have m' (r : Pair) : Measurable fun f : RealPair =>
      (∏ i, (gauss σ.1 (1024 * f.1 i + u.1 i)).map (fun z => (z + t.1 i) % 1024) (r.1 i)) *
        ∏ i, (gauss σ.2 (1024 * f.2 i + u.2 i)).map (fun z => (z + t.2 i) % 1024) (r.2 i) :=
    ((m h1 u.1 t.1 r.1).fun_comp measurable_fst).fun_mul ((m h2 u.2 t.2 r.2).fun_comp measurable_snd)
  rw [lintegral_congr e, lintegral_tsum fun r => ((m' r).mul_const _).aemeasurable, mean]
  refine tsum_congr fun r => ?_
  rw [lintegral_mul_const _ (m' r), fractions, indep₂_apply]
  refine congrArg (· * _) ((lintegral_prod_mul (m h1 u.1 t.1 r.1).aemeasurable (m h2 u.2 t.2 r.2).aemeasurable).trans ?_)
  rw [cube, cube, lintegral_each _ fun i => measurable_class h1 _ _ _, lintegral_each _ fun i => measurable_class h2 _ _ _]
  simp only [fraction_one h1, fraction_one h2]
end Pingo.Ramp.Proof
