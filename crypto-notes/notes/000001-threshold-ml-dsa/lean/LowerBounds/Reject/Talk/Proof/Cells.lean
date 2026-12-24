import LowerBounds.Reject.Talk.Statement
/-! # Cells of a separable space, and open sets as disjoint unions of boxes -/
noncomputable section
namespace LowerBounds.Reject.Talk
open MeasureTheory Function Set TopologicalSpace

variable {X : Type} [PseudoMetricSpace X] [SeparableSpace X] [Nonempty X]

theorem exists_near (r : ℕ) (v : X) : ∃ m, dist v (denseSeq X m) < 1 / (r + 1 : ℝ) :=
  (denseRange_denseSeq X).exists_dist_lt v Nat.one_div_pos_of_nat

open Classical in
/-- The first point of a dense sequence within `1 / (r + 1)` of `v`. -/
def cell (r : ℕ) (v : X) : ℕ := Nat.find (exists_near r v)

open Classical in
theorem dist_of_cell {r : ℕ} {v v' : X} (h : cell r v' = cell r v) : dist v' v < 2 / (r + 1 : ℝ) := by
  have h1 : dist v (denseSeq X (cell r v)) < 1 / (r + 1 : ℝ) := Nat.find_spec (exists_near r v)
  have h2 : dist v' (denseSeq X (cell r v')) < 1 / (r + 1 : ℝ) := Nat.find_spec (exists_near r v')
  rw [h] at h2
  refine (dist_triangle_right _ _ _).trans_lt ((add_lt_add h2 h1).trans_eq (by ring))

open Classical in
theorem measurable_cell [MeasurableSpace X] [OpensMeasurableSpace X] (r : ℕ) : Measurable (cell (X := X) r) :=
  measurable_find (exists_near r) fun m => (Metric.isOpen_ball (x := denseSeq X m)).measurableSet

/-- An open set of tuples is a countable disjoint union of boxes with measurable sides. -/
theorem exists_boxes [MeasurableSpace X] [OpensMeasurableSpace X] {T : ℕ} {O : Set (Fin T → X)} (hO : IsOpen O) :
    ∃ (a : (Σ r : ℕ, Fin r → Fin T → ℕ) → Prop) (A : (Σ r : ℕ, Fin r → Fin T → ℕ) → Fin T → Set X),
      (∀ w i, MeasurableSet (A w i)) ∧
      (∀ w w' (y : Fin T → X), (a w ∧ ∀ i, y i ∈ A w i) → (a w' ∧ ∀ i, y i ∈ A w' i) → w = w') ∧
      ∀ y : Fin T → X, y ∈ O ↔ ∃ w, a w ∧ ∀ i, y i ∈ A w i := by
  classical
  let In : ℕ → (Fin T → X) → Prop := fun r y => ∀ y' : Fin T → X, (∀ t < r, ∀ i, cell t (y' i) = cell t (y i)) → y' ∈ O
  have hIn : ∀ {r y y'}, (∀ t < r, ∀ i, cell t (y' i) = cell t (y i)) → In r y → In r y' :=
    fun h hy y'' h' => hy y'' fun t ht i => (h' t ht i).trans (h t ht i)
  let A : (Σ r : ℕ, Fin r → Fin T → ℕ) → Fin T → Set X := fun w i => {v | ∀ t : Fin w.1, cell t v = w.2 t i}
  refine ⟨fun w => ∀ y, (∀ i, y i ∈ A w i) → In w.1 y ∧ ∀ r < w.1, ¬In r y, A, fun w i => ?_, ?_, fun y => ⟨fun hy => ?_, ?_⟩⟩
  · simp only [A, ofPred_forall]
    exact MeasurableSet.iInter fun t => measurable_cell t (measurableSet_singleton _)
  · rintro ⟨r, c⟩ ⟨r', c'⟩ y ⟨h1, h2⟩ ⟨h3, h4⟩
    obtain rfl : r = r' := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      exacts [(h3 y h4).2 r h (h1 y h2).1, (h1 y h2).2 r' h (h3 y h4).1]
    exact congrArg _ (funext fun t => funext fun i => (h2 i t).symm.trans (h4 i t))
  · have hex : ∃ r, In r y := by
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hO y hy
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (half_pos hε)
      refine ⟨N + 1, fun y' h => hb ((dist_pi_lt_iff hε).2 fun i => (dist_of_cell (h N N.lt_succ_self i)).trans_le ?_)⟩
      calc 2 / (N + 1 : ℝ) = 2 * (1 / (N + 1 : ℝ)) := by ring
        _ ≤ ε := by linarith
    refine ⟨⟨Nat.find hex, fun t i => cell t (y i)⟩, fun y' h => ⟨hIn (fun t ht i => h i ⟨t, ht⟩) (Nat.find_spec hex),
      fun r hr h' => Nat.find_min hex hr (hIn (fun t ht i => (h i ⟨t, ht.trans hr⟩).symm) h')⟩, fun i t => rfl⟩
  · rintro ⟨w, h1, h2⟩
    exact (h1 y h2).1 y fun _ _ _ => rfl

end LowerBounds.Reject.Talk
