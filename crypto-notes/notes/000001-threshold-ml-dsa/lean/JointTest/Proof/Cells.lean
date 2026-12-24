import JointTest.Proof.Store
/-! # Cells that a kernel relates

Each call acts on the one cell that its label names. Let a kernel give the distribution of a cell of the first host from the cell of
the second, and let one call commute with this kernel. Then no program tells the two hosts apart. -/
noncomputable section
namespace JointTest.Cells
open Common Function Classical Store
variable {L X Y O Q α : Type} {A : O → Type} {R : Q → Type}

/-- The host whose calls of the first kind act on the cell of their label. Other calls pass. -/
def onCells (lab : O → L) (r : (o : O) → X → PMF (A o × X)) : (x : O ⊕ Q) → (L → X) → Prog Q R (Two A R x × (L → X))
  | .inl o, s => (fun a => (a.1, update s (lab o) a.2)) <$> sample (r o (s (lab o)))
  | .inr x, s => (·, s) <$> call x
variable (K : L → Y → PMF X) (x₀ : X) (y₀ : Y)
/-- The cells of the first host have the distribution `μ` when those of the second are `s`. -/
inductive Spread : (L → Y) → PMF (L → X) → Prop
  | none : Spread (fun _ => y₀) (PMF.pure fun _ => x₀)
  | some {s μ} (i : L) (y : Y) : Spread s μ → s i = y₀ → Spread (update s i y) ((K i y).bind fun v => μ.map (update · i v))
variable {K x₀ y₀}
theorem Spread.pull (K0 : ∀ i, K i y₀ = PMF.pure x₀) {s μ} (h : Spread K x₀ y₀ s μ) (i : L) :
    ∃ μ', Spread K x₀ y₀ (update s i y₀) μ' ∧ μ = (K i (s i)).bind fun v => μ'.map (update · i v) := by
  induction h with
  | none =>
    refine ⟨_, by rw [update_eq_self i]; exact .none, ?_⟩
    rw [K0, PMF.pure_bind, PMF.pure_map, update_eq_self i]
  | @some s μ j y h hj ih =>
    by_cases e : i = j
    · subst e
      exact ⟨μ, by rw [update_idem, ← hj, update_eq_self, hj]; exact h, by rw [update_self]⟩
    · obtain ⟨μ', h', rfl⟩ := ih
      refine ⟨_, update_comm e _ _ s ▸ h'.some j y (by rw [update_of_ne (Ne.symm e), hj]), ?_⟩
      simp only [PMF.map_bind, PMF.map_comp, update_of_ne e]
      rw [PMF.bind_comm]
      refine congrArg _ (funext fun v => congrArg _ (funext fun v' => congrArg (PMF.map · μ') (funext fun t => ?_)))
      exact update_comm e _ _ t
variable {lab : O → L} {r : (o : O) → X → PMF (A o × X)} {l : (o : O) → Y → PMF (A o × Y)} {Inv : L → Y → Prop}
theorem run_eq (K0 : ∀ i, K i y₀ = PMF.pure x₀) (keep : ∀ o y, Inv (lab o) y → ∀ a ∈ (l o y).support, Inv (lab o) a.2)
    (step : ∀ o y, Inv (lab o) y → (K (lab o) y).bind (r o) = (l o y).bind fun a => (K (lab o) a.2).map (a.1, ·))
    {τ : Type} (g : (x : Q) → τ → PMF (R x × τ)) (p : Prog (O ⊕ Q) (Two A R) α) {s μ} (h : Spread K x₀ y₀ s μ) (hs : ∀ i, Inv i (s i))
    (u : τ) : (μ.bind fun t => served g (onCells lab r) p t u) = served g (onCells lab l) p s u := by
  induction p generalizing s μ u with
  | ret a => simp only [served_ret, PMF.bind_const]
  | draw d k ih =>
    simp only [served_draw]
    rw [PMF.bind_comm]
    exact congrArg d.bind (funext fun b => ih b h hs u)
  | ask x k ih =>
    simp only [served_ask]
    rcases x with o | x
    · obtain ⟨μ', h', rfl⟩ := h.pull K0 (lab o)
      simp only [onCells, lawWith_map, lawWith_sample, PMF.bind_map, PMF.map_comp, comp_def, PMF.bind_bind, update_self, update_idem]
      have sp := congrArg (PMF.bind · fun a : A o × X => μ'.bind fun t => served g (onCells lab r) (k a.1) (update t (lab o) a.2) u)
        (step o _ (hs _))
      simp only [PMF.bind_bind, PMF.bind_map, comp_def] at sp
      refine Eq.trans (congrArg _ (funext fun v => PMF.bind_comm ..)) (sp.trans (bind_congr_support _ fun a ha => ?_))
      have next := h'.some (lab o) a.2 (update_self ..)
      rw [update_idem] at next
      rw [← ih a.1 next (fun i => ?_) u]
      · simp only [PMF.bind_bind, PMF.bind_map, comp_def]
      · by_cases e : i = lab o
        · subst e; rw [update_self]; exact keep o _ (hs _) a ha
        · rw [update_of_ne e]; exact hs i
    · simp only [onCells, lawWith_map, lawWith_call, PMF.bind_map, comp_def]
      rw [PMF.bind_comm]
      exact congrArg _ (funext fun r => ih r.1 h hs r.2)
/-- **Cells that a kernel relates give one distribution.** -/
theorem same (K0 : ∀ i, K i y₀ = PMF.pure x₀) (start : ∀ i, Inv i y₀)
    (keep : ∀ o y, Inv (lab o) y → ∀ a ∈ (l o y).support, Inv (lab o) a.2)
    (step : ∀ o y, Inv (lab o) y → (K (lab o) y).bind (r o) = (l o y).bind fun a => (K (lab o) a.2).map (a.1, ·))
    (p : Prog (O ⊕ Q) (Two A R) α) :
    (Prod.fst <$> p.serve (onCells lab r) fun _ => x₀).Same (Prod.fst <$> p.serve (onCells lab l) fun _ => y₀) := fun _ g u =>
  (PMF.pure_bind (fun _ => x₀) fun t => served g (onCells lab r) p t u).symm.trans (run_eq K0 keep step g p .none start u)
end JointTest.Cells
