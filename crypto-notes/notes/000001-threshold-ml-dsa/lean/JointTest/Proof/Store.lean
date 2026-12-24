import Common.Tools.Same
import Common.Tools.Given
/-! # Hidden cells that are drawn early or late

A program keeps secrets in cells. It fills a cell by a draw, moves it by a kernel, and learns of it only through `ask`. The eager
store draws at once. The lazy store keeps the distribution of each cell given what was shown. No program tells them apart. -/
noncomputable section
namespace JointTest.Store
open Common Function Classical
variable {I X Y Q α : Type} {R : Q → Type}

/-- Fill a cell, move it, or run a kernel on it that shows a value and leaves a new content. -/
inductive Op (I X Y : Type) | put (i : I) (p : PMF X) | step (i : I) (f : X → PMF X) | ask (i : I) (f : X → PMF (Y × X))
abbrev Op.Ans : Op I X Y → Type | put .. | step .. => Unit | ask .. => Option Y
/-- The store that draws at once. Other calls pass. -/
def eager : (x : Op I X Y ⊕ Q) → (I → Option X) → Prog Q R (Two Op.Ans R x × (I → Option X))
  | .inl (.put i p), s => (fun v => ((), update s i (some v))) <$> sample p
  | .inl (.step i f), s => (s i).elim (pure ((), s)) fun v => (fun v => ((), update s i (some v))) <$> sample (f v)
  | .inl (.ask i f), s => (s i).elim (pure (none, s)) fun v => (fun r => (some r.1, update s i (some r.2))) <$> sample (f v)
  | .inr x, s => (·, s) <$> call x
/-- The content of a cell once the kernel has shown `y`. -/
def after (p : PMF (Y × X)) (y : Y) : PMF X := (given p (·.1 = y)).map (·.2)
/-- The store that keeps distributions. -/
def late : (x : Op I X Y ⊕ Q) → (I → Option (PMF X)) → Prog Q R (Two Op.Ans R x × (I → Option (PMF X)))
  | .inl (.put i p), s => pure ((), update s i (some p))
  | .inl (.step i f), s => pure ((), update s i ((s i).map (·.bind f)))
  | .inl (.ask i f), s => (s i).elim (pure (none, s)) fun p =>
      (fun y => (some y, update s i (some (after (p.bind f) y)))) <$> sample ((p.bind f).map (·.1))
  | .inr x, s => (·, s) <$> call x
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
/-- A kernel that shows the whole content and keeps it leaves a point mass. -/
theorem after_get (p : PMF X) (g : X → Y) (hg : Injective g) {x : X} (hx : x ∈ p.support) :
    after (p.bind fun v => pure (g v, v)) (g x) = pure x := by
  have ne : (p.bind fun v => (pure (g v, v) : PMF (Y × X))).toOuterMeasure {r | r.1 = g x} ≠ 0 :=
    event_ne_zero_iff.2 ⟨(g x, x), rfl, (PMF.mem_support_bind_iff ..).2 ⟨x, hx, (PMF.mem_support_pure_iff ..).2 rfl⟩⟩
  have all : ∀ r ∈ (given (p.bind fun v => (pure (g v, v) : PMF (Y × X))) fun r => r.1 = g x).support, r.2 = x := fun r hr => by
    have a := given_passes ne hr
    obtain ⟨v, -, hv⟩ := (PMF.mem_support_bind_iff ..).1 (support_given_subset hr)
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hv
    exact hg a
  refine ext_mean fun φ => ?_
  rw [after, mean_map]
  exact (mean_congr _ fun r hr => by rw [all r hr]).trans ((mean_const ..).trans (mean_pure ..).symm)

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
theorem run_eq {τ : Type} (g : (x : Q) → τ → PMF (R x × τ)) (p : Prog (Op I X Y ⊕ Q) (Two Op.Ans R) α)
    {s : I → Option (PMF X)} {μ} (h : Fills s μ) (u : τ) : (μ.bind fun t => served g eager p t u) = served g late p s u := by
  induction p generalizing s μ u with
  | ret a => simp only [served_ret, PMF.bind_const]
  | draw l k ih =>
    simp only [served_draw]
    rw [PMF.bind_comm]
    exact congrArg l.bind (funext fun b => ih b h u)
  | ask x k ih =>
    simp only [served_ask]
    rcases x with (⟨i, p⟩ | ⟨i, f⟩ | ⟨i, f⟩) | x
    · simp only [eager, late, lawWith_map, lawWith_sample, lawWith_pure, PMF.pure_bind, PMF.bind_map, PMF.map_comp, comp_def]
      rw [← ih () (h.put i p) u, PMF.bind_comm]
      simp only [PMF.bind_bind, PMF.bind_map, comp_def]
    · rcases e : s i with _ | p
      · simp only [late, e, Option.map_none, lawWith_pure, PMF.pure_bind]
        rw [← e, update_eq_self, ← ih () h u]
        refine bind_congr_support _ fun t ht => ?_
        simp only [eager, h.empty e t ht, Option.elim_none, lawWith_pure, PMF.pure_bind]
      · obtain ⟨μ', h', rfl⟩ := h.pull e
        simp only [late, e, Option.map_some, lawWith_pure, PMF.pure_bind]
        have := h'.some i (p.bind f) (update_self ..)
        rw [update_idem] at this
        rw [← ih () this u]
        simp only [PMF.bind_bind, PMF.bind_map, comp_def, eager, update_self, Option.elim_some, lawWith_map, lawWith_sample,
          PMF.map_comp, update_idem]
        exact congrArg _ (funext fun v => PMF.bind_comm ..)
    · rcases e : s i with _ | p
      · simp only [late, e, Option.elim_none, lawWith_pure, PMF.pure_bind]
        rw [← ih none h u]
        refine bind_congr_support _ fun t ht => ?_
        simp only [eager, h.empty e t ht, Option.elim_none, lawWith_pure, PMF.pure_bind]
      · obtain ⟨μ', h', rfl⟩ := h.pull e
        simp only [late, e, Option.elim_some, lawWith_map, lawWith_sample, PMF.bind_map, PMF.map_comp, comp_def]
        have step (y : Y) := h'.some i (after (p.bind f) y) (update_self ..)
        simp only [update_idem] at step
        refine Eq.trans ?_ (congrArg _ (funext fun r : Y × X => ih (some r.1) (step r.1) u))
        have sp := congrArg (PMF.bind · fun r : Y × X => μ'.bind fun t =>
          served g eager (k (some r.1)) (update t i (some r.2)) u) (split_after (p.bind f))
        simp only [PMF.bind_bind, PMF.bind_map, comp_def] at sp
        simp only [PMF.bind_bind, PMF.bind_map, comp_def, eager, update_self, Option.elim_some, lawWith_map, lawWith_sample,
          PMF.map_comp, update_idem]
        refine Eq.trans ?_ sp.symm
        exact congrArg _ (funext fun v => PMF.bind_comm ..)
    · simp only [eager, late, lawWith_map, lawWith_call, PMF.bind_map, comp_def]
      rw [PMF.bind_comm]
      exact congrArg _ (funext fun r => ih r.1 h r.2)
/-- **Early and late draws agree**, under every host of the other calls. -/
theorem same (p : Prog (Op I X Y ⊕ Q) (Two Op.Ans R) α) :
    (Prod.fst <$> p.serve eager fun _ => none).Same (Prod.fst <$> p.serve late fun _ => none) := fun _ g u =>
  (PMF.pure_bind (fun _ => none) fun t => served g eager p t u).symm.trans (run_eq g p Fills.none u)
end JointTest.Store
