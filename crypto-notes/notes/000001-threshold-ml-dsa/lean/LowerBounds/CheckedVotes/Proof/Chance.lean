import LowerBounds.CheckedVotes.Statement
/-! # Chances of events, and runs of programs

The union bound and the bound under a draw, for chances written as prob (p.map E), and the run of a program whose
result is mapped. -/
noncomputable section
namespace LowerBounds.CheckedVotes
open Classical Finset Common MeasureTheory
open scoped ENNReal

theorem map_true {α : Type} (p : PMF α) (E : α → Prop) : (p.map E) True = p.toOuterMeasure {a | E a} := by
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  congr 1
  ext a
  simp

theorem outer_le_one {α : Type} (p : PMF α) (s : Set α) : p.toOuterMeasure s ≤ 1 := by
  rw [PMF.toOuterMeasure_apply, ← PMF.tsum_coe p]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases hx : x ∈ s <;> simp [hx]

theorem outer_ne_top {α : Type} (p : PMF α) (s : Set α) : p.toOuterMeasure s ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (outer_le_one p s)

/-- The union bound: if E implies F or G wherever the distribution can land, then E is at most as likely as F and G
together. -/
theorem prob_le_add {α : Type} (p : PMF α) (E F G : α → Prop) (h : ∀ a ∈ p.support, E a → F a ∨ G a) :
    prob (p.map E) ≤ prob (p.map F) + prob (p.map G) := by
  unfold prob
  rw [map_true, map_true, map_true]
  have hsub : {a | E a} ∩ p.support ⊆ {a | F a} ∪ {a | G a} := fun a ha => h a ha.2 ha.1
  have h1 : p.toOuterMeasure {a | E a} ≤ p.toOuterMeasure {a | F a} + p.toOuterMeasure {a | G a} := by
    rw [← PMF.toOuterMeasure_apply_inter_support]
    exact (measure_mono hsub).trans (measure_union_le _ _)
  rw [← ENNReal.toReal_add (outer_ne_top _ _) (outer_ne_top _ _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨outer_ne_top _ _, outer_ne_top _ _⟩) h1

/-- If E implies F wherever the distribution can land, then E is at most as likely as F. -/
theorem prob_mono {α : Type} (p : PMF α) (E F : α → Prop) (h : ∀ a ∈ p.support, E a → F a) :
    prob (p.map E) ≤ prob (p.map F) := by
  have := prob_le_add p E F (fun _ => False) fun a ha he => Or.inl (h a ha he)
  have h0 : prob (p.map fun _ => False) = 0 := by
    unfold prob; rw [map_true]; simp
  linarith

/-- A draw followed by steps that each give a true proposition with chance at most c gives one with chance at most
c. -/
theorem bind_true_le {α : Type} (p : PMF α) (f : α → PMF Prop) (c : ℝ≥0∞) (h : ∀ a, f a True ≤ c) :
    (p.bind f) True ≤ c := by
  rw [PMF.bind_apply]
  calc ∑' a, p a * f a True ≤ ∑' a, p a * c := ENNReal.tsum_le_tsum fun a => mul_le_mul_of_nonneg_left (h a) (by simp)
    _ = c := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- A uniform string meets a test that one string alone passes with chance at most one over the number of strings. -/
theorem uniform_true_le {Sd : Type} [Fintype Sd] [Nonempty Sd] (E : Sd → Prop) (t : Sd) (h : ∀ s, E s → s = t) :
    ((PMF.uniformOfFintype Sd).map E) True ≤ (Fintype.card Sd : ℝ≥0∞)⁻¹ := by
  rw [map_true]
  calc (PMF.uniformOfFintype Sd).toOuterMeasure {s | E s} ≤ (PMF.uniformOfFintype Sd).toOuterMeasure {t} :=
        measure_mono fun s hs => h s hs
    _ = _ := by rw [PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFintype_apply]

/-- Mapping the result of a program maps the result of its run. -/
theorem runLog_map {Q R α β : Type} (g : Q → R) (f : α → β) (p : Prog Q (fun _ => R) α) :
    runLog g (f <$> p) = (runLog g p).map fun r => (f r.1, r.2) := by
  change runLog g (p.bind fun a => .ret (f a)) = _
  induction p with
  | ret a => simp [Prog.bind, runLog, PMF.pure_map]
  | draw q k ih => simp only [Prog.bind, runLog, ih, PMF.map_bind]
  | ask x k ih => simp only [Prog.bind, runLog, ih, PMF.map_comp]; rfl

end LowerBounds.CheckedVotes
