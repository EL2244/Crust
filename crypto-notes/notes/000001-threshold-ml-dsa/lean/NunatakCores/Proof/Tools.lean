import Common.Tools.Coupled
import Common.Tools.Same
import Common.KeyOnly.Proof.Whole
/-! # General tools: a store of cells drawn early or late, runs until a doomed state, and sums under a random oracle -/
noncomputable section
namespace NunatakCores
open Classical Function Common MeasureTheory
open scoped ENNReal
variable {ι β α σ τ Q : Type} {R : Q → Type}

/-! ## A store -/
/-- Sets a cell to a value drawn from a distribution, or reads a cell. -/
inductive Op (ι β : Type) | put (i : ι) (p : PMF β) | get (i : ι)
abbrev Op.Ans : Op ι β → Type | put .. => Unit | get _ => β
/-- A cell holds a distribution, which is a point once the value is drawn. Cells that `late` names are drawn at the first reading. -/
def store (late : ι → Prop) : (x : Op ι β) → (ι → PMF β) → PMF (x.Ans × (ι → PMF β))
  | .put i p, c => if late i then .pure ((), update c i p) else p.map fun v => ((), update c i (.pure v))
  | .get i, c => (c i).map fun v => (v, update c i (.pure v))

/-- Drawing a cell ahead changes no result. -/
theorem store_collapse (late : ι → Prop) (D : Prog (Op ι β) Op.Ans α) (φ : α → ℝ≥0∞) (i : ι) (c : ι → PMF β) :
    mean (c i) (fun v => mean (lawWith (store late) D (update c i (.pure v))) fun r => φ r.1) =
      mean (lawWith (store late) D c) fun r => φ r.1 := by
  induction D generalizing c with
  | ret a => simp only [lawWith, mean_pure, mean_const]
  | draw l k ih => simp only [lawWith, mean_bind]; rw [mean_comm]; simp only [ih]
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    cases x with
    | put j p =>
      by_cases e : j = i
      · subst e
        by_cases h : late j <;> simp only [store, h, if_true, if_false, mean_pure, mean_map, update_idem, mean_const]
      · by_cases h : late j
        · simp only [store, h, if_true, mean_pure]
          rw [← ih () (update c j p), update_of_ne (Ne.symm e)]
          simp only [update_comm e]
        · simp only [store, h, if_false, mean_map]
          rw [mean_comm]
          refine congrArg _ (funext fun v => ?_)
          rw [← ih () (update c j (.pure v)), update_of_ne (Ne.symm e)]
          simp only [update_comm e]
    | get j =>
      by_cases e : j = i
      · subst e
        simp only [store, mean_map, update_self, mean_pure, update_idem]
      · simp only [store, mean_map, update_of_ne e]
        rw [mean_comm]
        refine congrArg _ (funext fun v => ?_)
        rw [← ih v (update c j (.pure v)), update_of_ne (Ne.symm e)]
        simp only [update_comm e]
/-- **Early or late.** The result has one distribution, whichever cells are drawn late. -/
theorem store_late (late late' : ι → Prop) (D : Prog (Op ι β) Op.Ans α) (φ : α → ℝ≥0∞) (c : ι → PMF β) :
    mean (lawWith (store late) D c) (fun r => φ r.1) = mean (lawWith (store late') D c) fun r => φ r.1 := by
  induction D generalizing c with
  | ret a => rfl
  | draw l k ih => simp only [lawWith, mean_bind, ih]
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    cases x with
    | put j p =>
      have one (l : ι → Prop) : mean (store l (.put j p) c) (fun r => mean (lawWith (store late') (k r.1) r.2) fun r => φ r.1) =
          mean (lawWith (store late') (k ()) (update c j p)) fun r => φ r.1 := by
        by_cases h : l j
        · simp only [store, h, if_true, mean_pure]
        · simp only [store, h, if_false, mean_map]
          rw [← store_collapse late' (k ()) φ j (update c j p), update_self]
          simp only [update_idem]
      simp only [ih]
      rw [one, one]
    | get j => simp only [store, mean_map, ih]

/-! ## Two hosts along a run, until the first is doomed -/
theorem mean_le_until {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Rel : σ → τ → Prop} {Doom : σ → Prop}
    (stays : ∀ x s, Doom s → ∀ r ∈ (h x s).support, Doom r.2)
    (step : ∀ x s t, Rel s t → ¬ Doom s → Coupled (fun r r' => Doom r.2 ∨ r.1 = r'.1 ∧ Rel r.2 r'.2) 1 0 (h x s) (h' x t))
    {F : α × σ → ℝ≥0∞} {F' : α × τ → ℝ≥0∞} (one : ∀ r, F r ≤ 1) (zero : ∀ a s, Doom s → F (a, s) = 0)
    (le : ∀ a s t, Rel s t → F (a, s) ≤ F' (a, t)) (D : Prog Q R α) {s : σ} {t : τ} (hs : Rel s t) :
    mean (lawWith h D s) F ≤ mean (lawWith h' D t) F' := by
  have dead (D : Prog Q R α) (s : σ) (d : Doom s) : mean (lawWith h D s) F = 0 :=
    le_antisymm (mean_le _ fun r hr => (zero r.1 r.2 (lawWith_inv stays D d r hr)).le) zero_le
  induction D generalizing s t with
  | ret a => simpa only [lawWith, mean_pure] using le a s t hs
  | draw l k ih => simp only [lawWith, mean_bind]; exact mean_mono _ fun b _ => ih b hs
  | ask x k ih =>
    by_cases d : Doom s
    · rw [dead _ s d]; exact zero_le
    simp only [lawWith, mean_bind]
    have := step x s t hs d (fun r => mean (lawWith h (k r.1) r.2) F) (fun r => mean (lawWith h' (k r.1) r.2) F')
      (fun r => mean_le_one _ one) (by
        rintro ⟨r, s'⟩ ⟨r', t'⟩ (e | ⟨e, e'⟩)
        · exact (dead _ s' e).le.trans zero_le
        · cases e; exact ih r e')
    simpa only [one_mul, add_zero] using this

/-! ## A value that one call alone reads -/
/-- The hosts `h b` read `b` only at a call that leads from `Before` out of it, and never after. Then `b` may be drawn at this call. -/
theorem mean_once {γ : Type} (μ : PMF γ) {h : γ → (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → σ → PMF (R x × σ)}
    {After : σ → Prop} (stays : ∀ x s, After s → ∀ r ∈ (h' x s).support, After r.2)
    (after : ∀ b x s, After s → h b x s = h' x s)
    (before : ∀ x s, ¬ After s → (∀ b, h b x s = h' x s) ∨ (μ.bind (fun b => h b x s) = h' x s ∧ ∀ r ∈ (h' x s).support, After r.2))
    (D : Prog Q R α) (F : α × σ → ℝ≥0∞) (s : σ) :
    mean μ (fun b => mean (lawWith (h b) D s) F) = mean (lawWith h' D s) F := by
  have late (b : γ) (D : Prog Q R α) (s : σ) (a : After s) : lawWith (h b) D s = lawWith h' D s :=
    (lawWith_congr (fun x s a => (after b x s a).symm) stays D a).symm
  induction D generalizing s with
  | ret a => simp only [lawWith, mean_pure, mean_const]
  | draw l k ih => simp only [lawWith, mean_bind]; rw [mean_comm]; simp only [ih]
  | ask x k ih =>
    by_cases a : After s
    · simp only [late _ _ s a, mean_const]
    simp only [lawWith, mean_bind]
    rcases before x s a with e | ⟨e, e'⟩
    · simp only [e]; rw [mean_comm]; simp only [ih]
    · rw [← e, mean_bind]
      refine mean_congr _ fun b hb => mean_congr _ fun r hr => ?_
      rw [late b _ _ (e' r (e ▸ (PMF.mem_support_bind_iff _ _ _).2 ⟨b, hb, hr⟩))]

/-! ## From fixed functions to a random oracle -/
/-- A bound between sums of two chances that holds under each fixed function holds under a random oracle. -/
theorem pr_add_le (p₁ p₂ q₁ q₂ : P Prop) {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ g : Bytes → Out, fixed (V := fun _ => Out) g p₁ True + fixed (V := fun _ => Out) g p₂ True ≤
      fixed (V := fun _ => Out) g q₁ True + fixed (V := fun _ => Out) g q₂ True + .ofReal d) :
    Pr p₁ + Pr p₂ ≤ Pr q₁ + Pr q₂ + d := by
  let ν : (z : Bytes) → PMF Out := fun _ => unif Out
  have key : lazy ν p₁ (fun _ => none) True + lazy ν p₂ (fun _ => none) True ≤
      lazy ν q₁ (fun _ => none) True + lazy ν q₂ (fun _ => none) True + .ofReal d := by
    let _ : MeasurableSpace Out := ⊤
    have : DiscreteMeasurableSpace Out := ⟨fun _ => trivial⟩
    have m (p : P Prop) : Measurable fun g : Bytes → Out =>
        avg (fixed (V := fun _ => Out) (cover (fun _ => none) g) p) fun a => if a then 1 else 0 :=
      (measurable_fixed p _).comp (measurable_cover _)
    simp only [← KeyOnly.Whole.avg_true, lazy_eq_integral] at h ⊢
    rw [← lintegral_add_left (m p₁), ← lintegral_add_left (m q₁)]
    refine (lintegral_mono fun g => h _).trans (le_of_eq ?_)
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  have top (p : P Prop) : lazy ν p (fun _ => none) True ≠ ⊤ := PMF.apply_ne_top _ _
  simp only [Pr, law_eq_lazy]
  rw [← ENNReal.toReal_add (top _) (top _), ← ENNReal.toReal_add (top _) (top _)]
  exact toReal_le_add_ofReal (ENNReal.add_ne_top.2 ⟨top _, top _⟩) hd key
theorem pr_le (p q : P Prop)
    (h : ∀ g : Bytes → Out, fixed (V := fun _ => Out) g p True ≤ fixed (V := fun _ => Out) g q True) : Pr p ≤ Pr q := by
  have := pr_add_le p (pure False) q (pure False) le_rfl fun g => by
    rw [ENNReal.ofReal_zero, add_zero]; exact add_le_add (h g) le_rfl
  linarith
end NunatakCores
