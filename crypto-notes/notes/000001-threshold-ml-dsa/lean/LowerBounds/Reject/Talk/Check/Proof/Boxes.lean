import LowerBounds.Reject.Talk.Proof.Cells
import LowerBounds.Reject.Talk.Proof.Fixed
/-! # The error of a simulation, box by box

A check on the responses lies within an open set of nearly the same chance, and the open set is a disjoint union of
boxes. A simulation names the box that holds its response. Its errors over the boxes add up to the error under the
check, plus the chance of the gap between the check and the open set. -/
noncomputable section
namespace LowerBounds.Reject.Talk.Check
open MeasureTheory ProbabilityTheory Real Function Finset
open LowerBounds.Reject.Gauss (Vec State hell Model)
open scoped ENNReal NNReal

theorem hell_le (a b : ℝ) (ha : 0 ≤ a) : hell a b ≤ hell 0 b + a := by
  have h := mul_nonneg (sqrt_nonneg a) (sqrt_nonneg b)
  have e := sq_sqrt ha
  simp only [hell, sqrt_zero]; nlinarith

/-- The errors of the boxes add up to the error of the check, plus the mass between the check and the open set. -/
theorem sum_hell_le {W Y : Type} (box : W → Y → Prop) (hu : ∀ w w' y, box w y → box w' y → w = w') {C O : Set Y}
    (hO : ∀ y, y ∈ O ↔ ∃ w, box w y) (y : Y) [Decidable (y ∈ C)] [∀ w, Decidable (box w y)] {φ q : ℝ} (g : ℝ)
    (hφ : 0 ≤ φ) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    ∑' w, ENNReal.ofReal (hell (φ * if box w y then q else 0) (if box w y then g else 0)) ≤
      ENNReal.ofReal (hell (φ * if y ∈ C then q else 0) g) + ENNReal.ofReal φ * (O \ C).indicator 1 y := by
  by_cases hy : y ∈ O
  · obtain ⟨w, hw⟩ := (hO y).1 hy
    rw [tsum_eq_single w fun w' hw' => by simp [if_neg fun h => hw' (hu _ _ _ h hw), hell], if_pos hw, if_pos hw]
    by_cases hC : y ∈ C
    · rw [if_pos hC]; exact le_self_add
    · rw [if_neg hC, mul_zero, Set.indicator_of_mem (show y ∈ O \ C from ⟨hy, hC⟩), Pi.one_apply, mul_one]
      refine (ENNReal.ofReal_le_ofReal ((hell_le _ g (mul_nonneg hφ hq)).trans
        (add_le_add_right (mul_le_of_le_one_right hφ hq1) _))).trans ENNReal.ofReal_add_le
  · have : ∀ w, ¬box w y := fun w h => hy ((hO y).2 ⟨w, h⟩)
    simp [this, hell]

variable {T R n : ℕ} {E X : Type} [MeasurableSpace X] (M : Model T R n E) (d : E) (j : Fin T) (μ : Measure X)
  {ρ : X → Fin T → Vec R n}

theorem measurable_response : Measurable fun s : State R n => s.2 + M.mul d s.1 :=
  measurable_snd.add ((M.measurable_mul d).comp measurable_fst)

/-- The distribution of the responses when the others' are `ρ x` and party `j`'s state is drawn afresh. -/
def fresh (ρ : X → Fin T → Vec R n) : Measure (Fin T → Vec R n) :=
  (μ.prod (M.stateDist j)).map fun p => update (ρ p.1) j (p.2.2 + M.mul d p.2.1)

instance [IsFiniteMeasure μ] : IsFiniteMeasure (fresh M d j μ ρ) := by unfold fresh; infer_instance

/-- The density of `j`'s response `z`, where the tuple of responses lies in `N`. -/
def within (N : Set (Fin T → Vec R n)) (y : Fin T → Vec R n) (u z : Vec R n) : ℝ≥0∞ :=
  ENNReal.ofReal (M.pieceDensity j (z - M.mul d u)) * N.indicator 1 (update y j z)

theorem measurable_within (hρ : Measurable ρ) {N : Set (Fin T → Vec R n)} (hN : MeasurableSet N) :
    Measurable fun p : (X × Vec R n) × Vec R n => within M d j N (ρ p.1.1) p.1.2 p.2 := by
  have a1 : Measurable fun p : (X × Vec R n) × Vec R n => p.2 - M.mul d p.1.2 :=
    measurable_snd.sub ((M.measurable_mul d).comp measurable_fst.snd)
  have a2 : Measurable fun p : (X × Vec R n) × Vec R n => update (ρ p.1.1) j p.2 :=
    measurable_update'.comp ((hρ.comp measurable_fst.fst).prodMk measurable_snd)
  have hI : Measurable (N.indicator (1 : (Fin T → Vec R n) → ℝ≥0∞)) := measurable_one.indicator hN
  have a3 := hI.comp a2
  exact ((M.measurable_pieceDensity j).comp a1).ennreal_ofReal.mul a3

theorem fresh_apply (h : M.PiecesOk) (hρ : Measurable ρ) {N : Set (Fin T → Vec R n)} (hN : MeasurableSet N) :
    ∫⁻ x, ∫⁻ u, ∫⁻ z, within M d j N (ρ x) u z ∂volume ∂M.keyDist j ∂μ = fresh M d j μ ρ N := by
  have hm : Measurable fun p : X × State R n => update (ρ p.1) j (p.2.2 + M.mul d p.2.1) :=
    measurable_update'.comp ((hρ.comp measurable_fst).prodMk ((measurable_response M d).comp measurable_snd))
  have hI : Measurable (N.indicator (1 : (Fin T → Vec R n) → ℝ≥0∞)) := measurable_one.indicator hN
  have h0 : Measurable fun p : X × State R n => N.indicator (1 : (Fin T → Vec R n) → ℝ≥0∞)
      (update (ρ p.1) j (p.2.2 + M.mul d p.2.1)) := hI.comp hm
  rw [fresh, ← lintegral_indicator_one hN, lintegral_map hI hm, lintegral_prod _ h0.aemeasurable]
  refine lintegral_congr fun x => ?_
  have h1 : Measurable fun s : State R n => N.indicator (1 : (Fin T → Vec R n) → ℝ≥0∞)
      (update (ρ x) j (s.2 + M.mul d s.1)) := h0.comp (measurable_prodMk_left (x := x))
  rw [Gauss.Model.stateDist, lintegral_prod _ h1.aemeasurable]
  refine lintegral_congr fun u => ?_
  have h2 : Measurable fun y : Vec R n => N.indicator (1 : (Fin T → Vec R n) → ℝ≥0∞)
      (update (ρ x) j (y + M.mul d u)) := h1.comp (measurable_prodMk_left (x := u))
  rw [M.lintegral_pieceDist j h h2]
  refine Eq.trans ?_ (lintegral_sub_right_eq_self _ (M.mul d u))
  simp only [sub_add_cancel, within]

/-- The errors of one party over the boxes. Here `q x u z` is the chance of a pass before the check. -/
theorem error_boxes (h : M.PiecesOk) (hρ : Measurable ρ) {W : Type} (box : W → (Fin T → Vec R n) → Prop)
    [∀ w y, Decidable (box w y)] (hu : ∀ w w' y, box w y → box w' y → w = w') {C O : Set (Fin T → Vec R n)}
    [∀ y, Decidable (y ∈ C)] (hO : ∀ y, y ∈ O ↔ ∃ w, box w y) (hN : MeasurableSet (O \ C)) (q : X → Vec R n → Vec R n → ℝ) (hq : ∀ x u z, 0 ≤ q x u z ∧ q x u z ≤ 1)
    (G : X × Vec R n → ℝ) :
    ∑' w, ∫⁻ x, ∫⁻ u, ∫⁻ z, ENNReal.ofReal (hell
        (M.pieceDensity j (z - M.mul d u) * if box w (update (ρ x) j z) then q x u z else 0)
        (if box w (update (ρ x) j z) then G (x, z) else 0)) ∂volume ∂M.keyDist j ∂μ ≤
      (∫⁻ x, ∫⁻ u, ∫⁻ z, ENNReal.ofReal (hell
        (M.pieceDensity j (z - M.mul d u) * if update (ρ x) j z ∈ C then q x u z else 0) (G (x, z)))
          ∂volume ∂M.keyDist j ∂μ) + fresh M d j μ ρ (O \ C) := by
  have hm := measurable_within M d j hρ hN
  have hm1 := hm.lintegral_prod_right' (ν := volume)
  have hm2 := hm1.lintegral_prod_right' (ν := M.keyDist j)
  rw [← fresh_apply M d j μ h hρ hN]
  refine (tsum_lintegral_le _ _).trans (le_trans (lintegral_mono fun x => ?_) (lintegral_add_right _ hm2).le)
  have hm3 := hm1.comp (measurable_prodMk_left (x := x))
  refine (tsum_lintegral_le _ _).trans (le_trans (lintegral_mono fun u => ?_) (lintegral_add_right _ hm3).le)
  have hm4 := hm.comp (measurable_prodMk_left (x := (x, u)))
  refine (tsum_lintegral_le _ _).trans (le_trans (lintegral_mono fun z => ?_) (lintegral_add_right _ hm4).le)
  exact sum_hell_le box hu hO _ _ (M.pieceDensity_nonneg j _) (hq x u z).1 (hq x u z).2

end LowerBounds.Reject.Talk.Check
