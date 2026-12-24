import Ml87.Glaze.Common.Tools.Same
import Ml87.Glaze.Common.Tools.Given
-- A copy of `JointTest.Proof.Store`, cut to what is used here, with no constant changed.
/-! # Hidden cells that are drawn early or late -/
noncomputable section
namespace JointTest.Store
open Common Function Classical
variable {I X Y Q α : Type} {R : Q → Type}

/-- Fill a cell, move it, or run a kernel on it that shows a value and leaves a new content. -/
inductive Op (I X Y : Type) | put (i : I) (p : PMF X) | step (i : I) (f : X → PMF X) | ask (i : I) (f : X → PMF (Y × X))
abbrev Op.Ans : Op I X Y → Type | put .. | step .. => Unit | ask .. => Option Y
/-- The content of a cell once the kernel has shown `y`. -/
def after (p : PMF (Y × X)) (y : Y) : PMF X := (given p (·.1 = y)).map (·.2)
/-- A draw splits into the shown value and the rest given it. -/
theorem split_after (p : PMF (Y × X)) : (p.map (·.1)).bind (fun y => (after p y).map (y, ·)) = p := by
  refine ext_mean fun φ => ?_
  rw [mean_bind, mean]
  have e (y : Y) : p.map (·.1) y * mean ((after p y).map (y, ·)) φ = mean p fun r => if r.1 = y then φ r else 0 := by
    have h := mul_mean_given p (·.1 = y) fun r => φ (y, r.2)
    rw [after, mean_map, mean_map]
    refine Eq.trans ?_ (h.trans (mean_congr _ fun r _ => ?_))
    · congr 1
      rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]; rfl
    · split_ifs with c
      · rw [← c]
      · rfl
  rw [tsum_congr e]
  simp only [mean]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun r => ?_
  rw [ENNReal.tsum_mul_left, tsum_eq_single r.1 fun y hy => if_neg hy.symm, if_pos rfl]
/-- The eager store has the distribution `μ` when the late store is `s`. -/
inductive Fills : (I → Option (PMF X)) → PMF (I → Option X) → Prop
  | none : Fills (fun _ => none) (PMF.pure fun _ => none)
  | some {s μ} (i : I) (p : PMF X) : Fills s μ → s i = none →
      Fills (update s i (some p)) (p.bind fun v => μ.map (update · i (some v)))
theorem Fills.empty {s : I → Option (PMF X)} {μ} (h : Fills s μ) {i : I} (hi : s i = Option.none) :
    ∀ t ∈ μ.support, t i = Option.none := by
  induction h with
  | none => intro t ht; rw [(PMF.mem_support_pure_iff ..).1 ht]
  | some j p h hj ih =>
    intro t ht
    obtain ⟨v, -, ht⟩ := (PMF.mem_support_bind_iff ..).1 ht
    obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 ht
    have ne : i ≠ j := fun e => by subst e; simp at hi
    rw [update_of_ne ne] at hi ⊢
    exact ih hi u hu
theorem Fills.pull {s : I → Option (PMF X)} {μ} (h : Fills s μ) {i : I} {p : PMF X} (hi : s i = Option.some p) :
    ∃ μ', Fills (update s i Option.none) μ' ∧ μ = p.bind fun v => μ'.map (update · i (Option.some v)) := by
  induction h with
  | none => cases hi
  | @some s μ j p' h hj ih =>
    by_cases e : i = j
    · subst e
      rw [update_self, Option.some.injEq] at hi; subst hi
      exact ⟨μ, by rw [update_idem, ← hj, update_eq_self]; exact h, rfl⟩
    · rw [update_of_ne e] at hi
      obtain ⟨μ', h', rfl⟩ := ih hi
      refine ⟨_, update_comm e _ _ s ▸ h'.some j p' (by rw [update_of_ne (Ne.symm e), hj]), ?_⟩
      simp only [PMF.map_bind, PMF.map_comp]
      rw [PMF.bind_comm]
      refine congrArg _ (funext fun v => congrArg _ (funext fun v' => congrArg (PMF.map · μ') (funext fun t => ?_)))
      exact update_comm e _ _ t
theorem Fills.put {s : I → Option (PMF X)} {μ} (h : Fills s μ) (i : I) (p : PMF X) :
    Fills (update s i (Option.some p)) (p.bind fun v => μ.map (update · i (Option.some v))) := by
  rcases e : s i with _ | p'
  · exact h.some i p e
  · obtain ⟨μ', h', rfl⟩ := h.pull e
    have := h'.some i p (update_self ..)
    rw [update_idem] at this
    convert this using 3 with v
    simp only [PMF.map_bind, PMF.map_comp, comp_def, update_idem, PMF.bind_const]
/-- The result of a served run, beside the state of the host below. -/
def served {σ τ Q' : Type} {R' : Q' → Type} (g : (x : Q) → τ → PMF (R x × τ)) (h : (x : Q') → σ → Prog Q R (R' x × σ))
    (p : Prog Q' R' α) (s : σ) (u : τ) : PMF (α × τ) := lawWith g (Prod.fst <$> p.serve h s) u
section
variable {σ τ Q' : Type} {R' : Q' → Type} (g : (x : Q) → τ → PMF (R x × τ)) (h : (x : Q') → σ → Prog Q R (R' x × σ))
theorem served_ret (a : α) (s : σ) (u : τ) : served g h (.ret a) s u = .pure (a, u) := rfl
theorem served_draw {β : Type} (l : PMF β) (k : β → Prog Q' R' α) (s : σ) (u : τ) :
    served g h (.draw l k) s u = l.bind fun b => served g h (k b) s u := rfl
theorem served_ask (x : Q') (k : R' x → Prog Q' R' α) (s : σ) (u : τ) :
    served g h (.ask x k) s u = (lawWith g (h x s) u).bind fun r => served g h (k r.1.1) r.1.2 r.2 := by
  simp only [served, Prog.serve, ← bind_eq, map_bind, lawWith_seq]
end
end JointTest.Store
