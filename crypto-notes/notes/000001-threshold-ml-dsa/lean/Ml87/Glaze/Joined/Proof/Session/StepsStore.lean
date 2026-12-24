import Ml87.Glaze.Joined.Proof.Session.Cells
-- A copy of `Glaze.Joined.Proof.Session.StepsStore` at the constants of ML-DSA-87.
/-! # Sessions: the store that draws at once is the late store with its cells drawn at the end -/
noncomputable section
namespace Glaze.Game.Joined.Sess
open Common hiding Vec
open Function Classical JointTest JointTest.Store
open scoped ENNReal
variable {Γ : Setting} {α : Type}

theorem fills_unique {I X : Type} {s : I → Option (PMF X)} {μ μ'} (h : Fills s μ) (h' : Fills s μ') : μ = μ' := by
  induction h generalizing μ' with
  | none =>
    refine ext_mean fun φ => ?_
    rw [mean_pure]
    exact ((mean_congr _ fun t ht => congrArg φ (funext fun i => h'.empty rfl t ht)).trans (mean_const ..)).symm
  | some i p h hi ih =>
    obtain ⟨ν, h'', rfl⟩ := h'.pull (update_self ..)
    rw [update_idem, ← hi, update_eq_self] at h''
    rw [ih h'']
/-- The late store: the distribution of each cell. -/
abbrev Laws (Γ : Setting) := Name Γ → Option (PMF (Cell Γ))
/-- The joint distribution of the cells of a late store. -/
def drawnFrom (s : Laws Γ) : PMF (Stock Γ) := if h : ∃ μ, Fills s μ then h.choose else .pure fun _ => none
theorem filled_eq {s : Laws Γ} {μ} (h : Fills s μ) : drawnFrom s = μ := by
  rw [drawnFrom, dif_pos ⟨μ, h⟩]; exact fills_unique (Exists.choose_spec ⟨μ, h⟩) h
/-- Only finitely many cells are filled. -/
def Finite (s : Laws Γ) : Prop := Fills s (drawnFrom s)
theorem finite_of {s : Laws Γ} {μ} (h : Fills s μ) : Finite s := by rw [Finite, filled_eq h]; exact h
theorem finite_none : Finite (Γ := Γ) fun _ => none := finite_of .none
theorem filled_none : drawnFrom (Γ := Γ) (fun _ => none) = .pure fun _ => none := filled_eq .none
theorem Finite.put {s : Laws Γ} (h : Finite s) (i p) : Finite (update s i (some p)) := finite_of (Fills.put h i p)
theorem later_finite (x) (s : Laws Γ) (h : Finite s) : ∀ r ∈ (later x s).support, Finite r.2 := by
  intro r hr
  rcases x with ⟨i, p⟩ | ⟨i, f⟩ | ⟨i, f⟩ <;> simp only [later] at hr
  · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact h.put i p
  · rw [(PMF.mem_support_pure_iff ..).1 hr]
    rcases e : s i with _ | p
    · simp only [Option.map_none]; rwa [← e, update_eq_self]
    · exact h.put i _
  · rcases e : s i with _ | p <;> simp only [e, Option.elim] at hr
    · rwa [(PMF.mem_support_pure_iff ..).1 hr]
    · obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact h.put i _
theorem now_step (x) {s : Laws Γ} (h : Finite s) :
    (drawnFrom s).bind (now x) = (later x s).bind fun r => (drawnFrom r.2).map (r.1, ·) := by
  refine ext_mean fun φ => ?_
  rcases x with ⟨i, p⟩ | ⟨i, f⟩ | ⟨i, f⟩
  · simp only [now, later, mean_bind, mean_map, mean_pure', filled_eq (Fills.put h i p)]
    exact mean_comm ..
  · rcases e : s i with _ | p
    · simp only [later, e, Option.map_none, mean_bind, mean_map, mean_pure']
      rw [← e, update_eq_self]
      exact mean_congr _ fun t ht => by simp only [now, Fills.empty h e t ht, Option.elim, mean_pure']
    · obtain ⟨μ, h', e'⟩ := Fills.pull h e
      have := h'.some i (p.bind f) (update_self ..)
      rw [update_idem] at this
      simp only [now, later, e, e', Option.map_some, mean_bind, mean_map, mean_pure', filled_eq this, update_self, Option.elim, update_idem]
      exact congrArg _ (funext fun v => mean_comm ..)
  · rcases e : s i with _ | p
    · simp only [later, e, Option.elim, mean_bind, mean_map, mean_pure']
      exact mean_congr _ fun t ht => by simp only [now, Fills.empty h e t ht, Option.elim, mean_pure']
    · obtain ⟨μ, h', e'⟩ := Fills.pull h e
      have step (y) := h'.some i (Store.after (p.bind f) y) (update_self ..)
      simp only [update_idem] at step
      have sp := congrArg (mean · fun r => mean μ fun t => φ (some r.1, update t i (some r.2))) (split_after (p.bind f))
      simp only [mean_bind, mean_map] at sp
      simp only [now, later, e, e', mean_bind, mean_map, fun y => filled_eq (step y), update_self, Option.elim, update_idem]
      exact (congrArg _ (funext fun v => mean_comm ..)).trans sp.symm
/-- **A run on the eager store is a run on the late store, after which the cells are drawn.** -/
theorem run_store (p : OnCells Γ α) {s : Laws Γ} (h : Finite s) :
    ((drawnFrom s).bind fun t => lawWith now p t) = (lawWith later p s).bind fun r => (drawnFrom r.2).map (r.1, ·) := by
  induction p generalizing s with
  | ret a => exact (PMF.pure_bind (a, s) fun r => (drawnFrom r.2).map (r.1, ·)).symm
  | draw l k ih =>
    simp only [lawWith, PMF.bind_bind]
    rw [PMF.bind_comm]
    exact congrArg l.bind (funext fun b => ih b h)
  | ask x k ih =>
    simp only [lawWith]
    rw [← PMF.bind_bind, now_step x h, PMF.bind_bind, PMF.bind_bind]
    refine bind_congr_support _ fun r hr => ?_
    rw [PMF.bind_map]
    exact ih r.1 (later_finite x s h r hr)
/-- A filled cell has its distribution. -/
theorem mean_filled {s : Laws Γ} (h : Finite s) {x p} (e : s x = some p) (φ : Option (Cell Γ) → ℝ≥0∞) :
    mean (drawnFrom s) (fun t => φ (t x)) = mean p fun v => φ (some v) := by
  obtain ⟨μ, -, e'⟩ := Fills.pull h e
  simp only [e', mean_bind, mean_map, update_self, mean_const]

end Glaze.Game.Joined.Sess
