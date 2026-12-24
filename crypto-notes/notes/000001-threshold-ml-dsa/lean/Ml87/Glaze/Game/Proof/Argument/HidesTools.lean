import Ml87.Glaze.JointTest.Proof.Store
import Common.OracleGames.Proof.Mean
import Common.OracleGames.Proof.Relabel
import Ml87.Glaze.Common.Ladder.Proof.Convolve
-- A copy of `Glaze.Game.Proof.Argument.HidesTools` at the constants of ML-DSA-87.
/-! # Hidden values beside a run, and fixed oracles with values in the support -/
noncomputable section
namespace Glaze.Game.Argument
open Common Function Classical JointTest.Store
open scoped ENNReal
variable {Q Z I X α β γ σ τ : Type} {R : Q → Type} {V : Z → Type}

/-- A bound for each fixed oracle with values in the support gives the bound for random oracles. -/
theorem lazy_le_of_support [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (p' : Prog Z V β) (φ : α → ℝ≥0∞) (φ' : β → ℝ≥0∞)
    (h : ∀ g, (∀ z, g z ∈ (ν z).support) → mean (fixed g p) φ ≤ mean (fixed g p') φ') :
    mean (lazy ν p fun _ => none) φ ≤ mean (lazy ν p' fun _ => none) φ' := by
  let m (z : Z) (v : V z) : V z := if v ∈ (ν z).support then v else (ν z).support_nonempty.some
  have keep (z) : (ν z).map (m z) = ν z := ext_mean fun ψ => by
    rw [mean_map]; exact mean_congr _ fun v hv => by simp only [m, if_pos hv]
  have clip {δ : Type} (g : (z : Z) → V z) (c : Prog Z V δ) :
      fixed g (Prod.fst <$> c.serve (fun z _ => (fun v => (m z v, ())) <$> call (id z)) ()) = fixed (fun z => m z (g z)) c := by
    induction c with
    | ret a => rfl
    | draw l k ih => exact congrArg l.bind (funext ih)
    | ask z k ih => exact ih _
  rw [← relabelled Z Z α V V ν ν id m p injective_id keep, ← relabelled Z Z β V V ν ν id m p' injective_id keep]
  refine averaged _ _ _ _ _ _ _ _ _ fun g => ?_
  refine (congrArg (mean · φ) (clip g p)).le.trans ((h _ fun z => ?_).trans (congrArg (mean · φ') (clip g p')).ge)
  by_cases c : g z ∈ (ν z).support
  · simpa only [m, if_pos c] using c
  · simpa only [m, if_neg c] using (ν z).support_nonempty.some_mem

/-- What a step may use of the values that the rest of a run gives. -/
structure Rest (Rel : τ → PMF X → Prop) (abs : τ → X → σ) (Won : τ → Prop) (Lost : σ → Prop) (F₁ : α × σ → ℝ≥0∞) (F₂ : α × τ → ℝ≥0∞) : Prop where
  le_one : ∀ r, F₁ r ≤ 1
  won : ∀ r, Won r.2 → 1 ≤ F₂ r
  lost : ∀ r, Lost r.2 → F₁ r = 0
  rel : ∀ a s μ, Rel s μ → mean μ (fun x => F₁ (a, abs s x)) ≤ F₂ (a, s)
/-- The first host holds hidden values, whose distribution the state of the second host describes. -/
theorem hidden_run {h₁ : (x : Q) → σ → PMF (R x × σ)} {h₂ : (x : Q) → τ → PMF (R x × τ)} {Rel : τ → PMF X → Prop} {abs : τ → X → σ}
    {Won : τ → Prop} {Lost : σ → Prop} (won : ∀ x s, Won s → ∀ r ∈ (h₂ x s).support, Won r.2)
    (lost : ∀ x s, Lost s → ∀ r ∈ (h₁ x s).support, Lost r.2)
    (step : ∀ x s μ F₁ F₂, Rel s μ → Rest Rel abs Won Lost F₁ F₂ → mean μ (fun t => mean (h₁ x (abs s t)) F₁) ≤ mean (h₂ x s) F₂)
    {φ₁ : α × σ → ℝ≥0∞} {φ₂ : α × τ → ℝ≥0∞} (last : Rest Rel abs Won Lost φ₁ φ₂) (p : Prog Q R α) {s μ} (hs : Rel s μ) :
    mean μ (fun t => mean (lawWith h₁ p (abs s t)) φ₁) ≤ mean (lawWith h₂ p s) φ₂ := by
  induction p generalizing s μ with
  | ret a => simpa only [lawWith, mean_pure] using last.rel a s μ hs
  | draw l k ih =>
    simp only [lawWith, mean_bind]
    rw [mean_comm]
    exact mean_mono _ fun b _ => ih b hs
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    exact step x s μ _ _ hs ⟨fun r => mean_le_one _ last.le_one,
      fun r hr => le_mean _ fun y hy => last.won y (lawWith_inv won _ hr y hy),
      fun r hr => (mean_congr _ fun y hy => last.lost y (lawWith_inv lost _ hr y hy)).trans (mean_const ..), fun a _ _ h => ih a h⟩

/-- Values that each pass of a loop draws given its result may be drawn after the loop. -/
theorem each_late (h : (x : Q) → σ → PMF (R x × σ)) {n : ℕ} {f : Fin n → Prog Q R α} {f' : Fin n → Prog Q R β} {K : Fin n → β → PMF γ}
    {j : β → γ → α} (e : ∀ i s, lawWith h (f i) s = (lawWith h (f' i) s).bind fun r => (K i r.1).map fun z => (j r.1 z, r.2)) (s : σ) :
    lawWith h (each n f) s = (lawWith h (each n f') s).bind fun r =>
      (each n fun i => K i (r.1 i)).map fun zs => (fun i => j (r.1 i) (zs i), r.2) := by
  induction n generalizing s with
  | zero =>
    simp only [each_zero, lawWith_pure, PMF.pure_bind, Ladder.pmf_pure, PMF.pure_map]
    congr 2; exact Subsingleton.elim ..
  | succ n ih =>
    simp only [Ladder.each_succ]
    simp only [each_succ, lawWith_seq, e, ih (fun i => e i.succ), lawWith_pure, PMF.bind_bind, PMF.bind_map, PMF.pure_bind, PMF.map_bind,
      PMF.map_comp, comp_def, Fin.cons_zero, Fin.cons_succ]
    refine congrArg _ (funext fun r => (PMF.bind_comm ..).trans (congrArg _ (funext fun r' => congrArg _ (funext fun z => ?_))))
    refine congrArg _ (funext fun zs => congrArg (fun v => PMF.pure (v, r'.2)) (funext fun i => ?_))
    refine Fin.cases ?_ (fun i => ?_) i <;> rfl

/-- Sets the cells that `ν` names. -/
def setAll : {n : ℕ} → (Fin n → I) → (Fin n → X) → (I → X) → I → X
  | 0, _, _, s => s
  | _ + 1, ν, v, s => update (setAll (fun i => ν i.succ) (fun i => v i.succ) s) (ν 0) (v 0)
theorem setAll_off {n : ℕ} {ν : Fin n → I} (v : Fin n → X) (s : I → X) {c : I} (h : ∀ i, c ≠ ν i) : setAll ν v s c = s c := by
  induction n with
  | zero => rfl
  | succ n ih => rw [setAll, update_of_ne (h 0), ih _ fun i => h i.succ]
theorem setAll_on {n : ℕ} {ν : Fin n → I} (inj : Injective ν) (v : Fin n → X) (s : I → X) (i : Fin n) : setAll ν v s (ν i) = v i := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    refine Fin.cases (update_self ..) (fun i => ?_) i
    rw [setAll, update_of_ne (inj.ne (Fin.succ_ne_zero i))]
    exact ih (inj.comp (Fin.succ_injective n)) _ i
theorem fills_all {s : I → Option (PMF X)} {μ} (h : Fills s μ) {n : ℕ} (ν : Fin n → I) (p : Fin n → PMF X) :
    Fills (setAll ν (fun i => some (p i)) s) ((each n p).bind fun zs => μ.map (setAll ν fun i => some (zs i))) := by
  induction n with
  | zero => rw [each_zero, Ladder.pmf_pure, PMF.pure_bind]; exact (PMF.map_id μ).symm ▸ h
  | succ n ih =>
    have := (ih (fun i => ν i.succ) fun i => p i.succ).put (ν 0) (p 0)
    simp only [Ladder.each_succ, PMF.bind_bind, PMF.bind_map, PMF.map_bind, PMF.map_comp] at this ⊢
    exact this

end Glaze.Game.Argument
