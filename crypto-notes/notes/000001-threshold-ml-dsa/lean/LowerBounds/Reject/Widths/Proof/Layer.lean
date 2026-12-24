import LowerBounds.Reject.Widths.Proof.Slice
/-! # Adding a coordinate keeps one sum more concentrated than another

`Peaked x' x`: every centred open interval, and the whole line, holds at least as much volume of sums for the widths
`x'` as for `x`. Adding one more uniform coordinate, of the same width on both sides, keeps this, by the layer-cake
formula: the window of the new coordinate is symmetric and falls away from 0. -/
noncomputable section
namespace LowerBounds.Reject.Widths
open MeasureTheory Set Function
open scoped ENNReal

variable {n : ℕ}

/-- The sums of the box `x'` are at least as concentrated around 0 as those of `x`. -/
def Peaked (x' x : Fin n → ℝ) : Prop :=
  (∀ l, mass x (Ioo (-l) l) ≤ mass x' (Ioo (-l) l)) ∧ mass x univ ≤ mass x' univ

/-- An open set that contains, with each point, all points nearer 0 is empty, the line or a centred interval. -/
theorem open_absDown {U : Set ℝ} (ho : IsOpen U) (hd : ∀ s ∈ U, ∀ s', |s'| ≤ |s| → s' ∈ U) :
    U = ∅ ∨ U = univ ∨ ∃ l, U = Ioo (-l) l := by
  rcases U.eq_empty_or_nonempty with h | hne
  · exact Or.inl h
  by_cases hb : BddAbove (abs '' U)
  · refine Or.inr (Or.inr ⟨sSup (abs '' U), ?_⟩)
    ext s
    rw [Set.mem_Ioo, ← abs_lt]
    constructor
    · intro hs
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ho s hs
      let s' := if 0 ≤ s then s + ε / 2 else s - ε / 2
      have hs' : s' ∈ U := hball (by
        simp only [Metric.mem_ball, Real.dist_eq, s']
        split_ifs <;> rw [abs_lt] <;> constructor <;> linarith)
      have h1 : |s'| ≤ sSup (abs '' U) := le_csSup hb ⟨s', hs', rfl⟩
      have h2 : |s| < |s'| := by
        simp only [s']
        split_ifs with h
        · rw [abs_of_nonneg h, abs_of_nonneg (by linarith)]; linarith
        · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
      linarith
    · intro hs
      obtain ⟨_, ⟨u, hu, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (hne.image _) hs
      exact hd u hu s hlt.le
  · refine Or.inr (Or.inl (Set.eq_univ_of_forall fun s => ?_))
    obtain ⟨_, ⟨u, hu, rfl⟩, hlt⟩ := not_bddAbove_iff.1 hb |s|
    exact hd u hu s hlt.le

theorem measurable_sum_coords : Measurable fun v : Fin n → ℝ => ∑ j, v j :=
  Finset.measurable_sum _ fun j _ => measurable_pi_apply j

theorem restrict_box_apply (x : Fin n → ℝ) {U : Set ℝ} (hU : MeasurableSet U) :
    volume.restrict (box x) {v : Fin n → ℝ | ∑ j, v j ∈ U} = mass x U := by
  rw [Measure.restrict_apply (show MeasurableSet {v : Fin n → ℝ | ∑ j, v j ∈ U} from
    hU.preimage measurable_sum_coords), mass]
  congr 1; ext v; simp [cut, box, and_comm]

/-- **Layer cake.** If `x'` is more peaked than `x`, every continuous, symmetric weight that falls away from 0 has a
larger integral over the sums of `x'`. -/
theorem lintegral_le_of_peaked {x x' : Fin n → ℝ} (hp : Peaked x' x) (h : ℝ → ℝ) (hc : Continuous h)
    (h0 : ∀ s, 0 ≤ h s) (hmono : ∀ s s', |s| ≤ |s'| → h s' ≤ h s) :
    ∫⁻ v in box x, ENNReal.ofReal (h (∑ j, v j)) ≤ ∫⁻ v in box x', ENNReal.ofReal (h (∑ j, v j)) := by
  have hm : Measurable fun v : Fin n → ℝ => h (∑ j, v j) := hc.measurable.comp measurable_sum_coords
  rw [lintegral_eq_lintegral_meas_lt _ (ae_of_all _ fun v => h0 _) hm.aemeasurable,
    lintegral_eq_lintegral_meas_lt _ (ae_of_all _ fun v => h0 _) hm.aemeasurable]
  refine lintegral_mono fun t => ?_
  have hU : IsOpen {s | t < h s} := isOpen_lt continuous_const hc
  have e : ∀ y : Fin n → ℝ, volume.restrict (box y) {v : Fin n → ℝ | t < h (∑ j, v j)} = mass y {s | t < h s} :=
    fun y => restrict_box_apply y hU.measurableSet
  rw [e, e]
  rcases open_absDown hU (fun s hs s' hs' => lt_of_lt_of_le hs (hmono s' s hs')) with h1 | h1 | ⟨l, h1⟩
  · rw [h1]; simp [mass, cut]
  · rw [h1]; exact hp.2
  · rw [h1]; exact hp.1 l

theorem wlen_abs (y l s : ℝ) : wlen y l |s| = wlen y l s := by
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, wlen, wlen]; ring_nf

theorem wlen_anti (y l : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : wlen y l b ≤ wlen y l a := by
  simp only [wlen, min_def]
  split_ifs <;> linarith

theorem wlen_mono (y l : ℝ) {s s' : ℝ} (h : |s| ≤ |s'|) : wlen y l s' ≤ wlen y l s := by
  rw [← wlen_abs y l s, ← wlen_abs y l s']
  exact wlen_anti y l (abs_nonneg s) h

theorem window_univ (y s : ℝ) : window y univ s = volume (Icc (-y) y) := by
  rw [window]; congr 1; ext u; simp [abs_le]

/-- **Adding a coordinate keeps the order.** -/
theorem peaked_insertNth {x x' : Fin n → ℝ} (hp : Peaked x' x) (i : Fin (n + 1)) (y : ℝ) :
    Peaked (i.insertNth y x') (i.insertNth y x) := by
  constructor
  · intro l
    rw [mass_insertNth _ _ _ measurableSet_Ioo, mass_insertNth _ _ _ measurableSet_Ioo]
    simp only [window_Ioo]
    have e : ∀ s, ENNReal.ofReal (wlen y l s) = ENNReal.ofReal (max (wlen y l s) 0) := fun s => by
      rcases le_total (wlen y l s) 0 with h | h
      · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
      · rw [max_eq_left h]
    simp only [e]
    refine lintegral_le_of_peaked hp _ (by unfold wlen; fun_prop) (fun s => le_max_right _ _) fun s s' h => ?_
    exact max_le_max (wlen_mono y l h) le_rfl
  · rw [mass_insertNth _ _ _ MeasurableSet.univ, mass_insertNth _ _ _ MeasurableSet.univ]
    simp only [window_univ, setLIntegral_const]
    have e : ∀ z : Fin n → ℝ, volume (box z) = mass z univ := fun z => by rw [mass, cut_univ]
    rw [e, e]
    exact mul_le_mul_of_nonneg_left hp.2 zero_le

end LowerBounds.Reject.Widths
