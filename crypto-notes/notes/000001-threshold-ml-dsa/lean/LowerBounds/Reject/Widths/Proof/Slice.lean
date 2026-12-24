import LowerBounds.Reject.Widths.Statement
/-! # Slices of the box

The volume of a box cut by a condition on the sum, split at one coordinate. -/
noncomputable section
namespace LowerBounds.Reject.Widths
open MeasureTheory Set Function
open scoped ENNReal

variable {n : ℕ}

/-- The box `|v_j| ≤ x_j`. -/
def box (x : Fin n → ℝ) : Set (Fin n → ℝ) := {v | ∀ j, |v j| ≤ x j}

/-- The points of the box whose sum lies in `D`. -/
def cut (x : Fin n → ℝ) (D : Set ℝ) : Set (Fin n → ℝ) := {v | (∀ j, |v j| ≤ x j) ∧ ∑ j, v j ∈ D}

/-- The volume of `cut x D`. -/
def mass (x : Fin n → ℝ) (D : Set ℝ) : ℝ≥0∞ := volume (cut x D)

/-- The length of the values `u` with `|u| ≤ y` and `u + s ∈ D`. -/
def window (y : ℝ) (D : Set ℝ) (s : ℝ) : ℝ≥0∞ := volume {u : ℝ | |u| ≤ y ∧ u + s ∈ D}

theorem measurableSet_box (x : Fin n → ℝ) : MeasurableSet (box x) := by
  simp only [box, Set.ofPred_forall]
  exact MeasurableSet.iInter fun j =>
    measurableSet_le (continuous_abs.comp (continuous_apply j)).measurable measurable_const

theorem cut_univ (x : Fin n → ℝ) : cut x univ = box x := by
  ext v; simp [cut, box]

theorem mass_insertNth (x : Fin n → ℝ) (i : Fin (n + 1)) (y : ℝ) {D : Set ℝ} (hD : MeasurableSet D) :
    mass (i.insertNth y x) D = ∫⁻ v in box x, window y D (∑ j, v j) := by
  have e := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
  set S : Set (ℝ × (Fin n → ℝ)) := {p | |p.1| ≤ y ∧ (∀ j, |p.2 j| ≤ x j) ∧ p.1 + ∑ j, p.2 j ∈ D} with hS
  have hSm : MeasurableSet S := by
    refine (measurableSet_le (continuous_abs.comp continuous_fst).measurable measurable_const).inter
      (MeasurableSet.inter ?_ (hD.preimage (measurable_fst.add (Finset.measurable_sum _ fun j _ =>
        (measurable_pi_apply j).comp measurable_snd))))
    show MeasurableSet {p : ℝ × (Fin n → ℝ) | ∀ j, |p.2 j| ≤ x j}
    rw [show {p : ℝ × (Fin n → ℝ) | ∀ j, |p.2 j| ≤ x j} = ⋂ j, {p | |p.2 j| ≤ x j} by ext; simp]
    exact MeasurableSet.iInter fun j =>
      measurableSet_le (continuous_abs.comp ((continuous_apply j).comp continuous_snd)).measurable measurable_const
  have hcut : cut (i.insertNth y x) D = MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i ⁻¹' S := by
    ext w
    simp only [cut, S, Set.mem_ofPred_eq, Set.mem_preimage]
    change _ ↔ |w i| ≤ y ∧ (∀ j, |i.removeNth w j| ≤ x j) ∧ w i + ∑ j, i.removeNth w j ∈ D
    rw [i.forall_iff_succAbove, Fin.sum_univ_succAbove _ i]
    simp [Fin.removeNth, and_assoc]
  rw [mass, hcut, e.measure_preimage hSm.nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_apply_symm hSm,
    ← lintegral_indicator (measurableSet_box x)]
  refine lintegral_congr fun v => ?_
  by_cases hv : v ∈ box x
  · rw [indicator_of_mem hv, window]
    congr 1; ext u; simp only [S, Set.mem_preimage, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hv, h.2⟩⟩
  · rw [indicator_of_notMem hv]
    convert measure_empty (μ := (volume : Measure ℝ))
    ext u; simp only [S, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun h => hv h.2.1

/-- The window of a centred open interval, in closed form. -/
def wlen (y l s : ℝ) : ℝ := min y (l - s) + min y (l + s)

theorem window_Ioo (y l s : ℝ) : window y (Ioo (-l) l) s = ENNReal.ofReal (wlen y l s) := by
  have h1 : {u : ℝ | |u| ≤ y ∧ u + s ∈ Ioo (-l) l} ⊆ Icc (max (-y) (-l - s)) (min y (l - s)) := by
    intro u hu
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo, abs_le] at hu
    simp only [Set.mem_Icc, max_le_iff, le_min_iff]
    refine ⟨⟨hu.1.1, by linarith [hu.2.1]⟩, hu.1.2, by linarith [hu.2.2]⟩
  have h2 : Ioo (max (-y) (-l - s)) (min y (l - s)) ⊆ {u : ℝ | |u| ≤ y ∧ u + s ∈ Ioo (-l) l} := by
    intro u hu
    simp only [Set.mem_Ioo, max_lt_iff, lt_min_iff] at hu
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo, abs_le]
    refine ⟨⟨hu.1.1.le, hu.2.1.le⟩, by linarith [hu.1.2], by linarith [hu.2.2]⟩
  have e : min y (l - s) - max (-y) (-l - s) = wlen y l s := by
    rw [wlen, show -l - s = -(l + s) by ring, max_neg_neg]; ring
  refine le_antisymm ?_ ?_
  · refine (measure_mono h1).trans ?_
    rw [Real.volume_Icc, e]
  · refine le_trans ?_ (measure_mono h2)
    rw [Real.volume_Ioo, e]

end LowerBounds.Reject.Widths
