import Common.Tools.Law
import Common.Tools.Mean

/-! # Values that are read once may be drawn first -/
noncomputable section
namespace RobustTables.Batch.Over.Early
open Common Finset Function Classical
open scoped ENNReal
variable {Q σ Ω α : Type} {R : Q → Type} {k : Ω → (x : Q) → σ → PMF (R x × σ)} {k₀ : (x : Q) → σ → PMF (R x × σ)} {Inv : σ → Prop}
  {Off : σ → Ω → Ω → Prop}

/-- A run does not tell two draws apart that agree on all cells that are not used. -/
theorem apart (same : ∀ x s ω ω', Off s ω ω' → k ω x s = k ω' x s) (grows : ∀ x s ω ω', Off s ω ω' → ∀ r ∈ (k ω x s).support, Off r.2 ω ω')
    (P : Prog Q R α) {ω ω'} : ∀ s, Off s ω ω' → lawWith (k ω) P s = lawWith (k ω') P s := by
  induction P with
  | ret a => exact fun _ _ => rfl
  | draw l f ih => exact fun s h => congrArg l.bind (funext fun b => ih b s h)
  | ask x f ih =>
    intro s h
    refine ext_mean fun φ => ?_
    show mean ((k ω x s).bind _) φ = mean ((k ω' x s).bind _) φ
    rw [mean_bind, mean_bind, ← same x s ω ω' h]
    exact mean_congr _ fun r hr => by rw [ih r.1 r.2 (grows x s ω ω' h r hr)]
/-- If each step on the first draws is the step with late draws, whole runs agree. -/
theorem run (μ : PMF Ω) (same : ∀ x s ω ω', Off s ω ω' → k ω x s = k ω' x s)
    (grows : ∀ x s ω ω', Off s ω ω' → ∀ r ∈ (k ω x s).support, Off r.2 ω ω') (keeps : ∀ x s, Inv s → ∀ r ∈ (k₀ x s).support, Inv r.2)
    (step : ∀ x s, Inv s → ∀ ψ : Ω → R x × σ → ℝ≥0∞, (∀ r ω ω', Off r.2 ω ω' → ψ ω r = ψ ω' r) →
      mean μ (fun ω => mean (k ω x s) (ψ ω)) = mean (k₀ x s) fun r => mean μ fun ω => ψ ω r)
    (P : Prog Q R α) (φ : α × σ → ℝ≥0∞) : ∀ s, Inv s → mean μ (fun ω => mean (lawWith (k ω) P s) φ) = mean (lawWith k₀ P s) φ := by
  induction P with
  | ret a => exact fun s _ => mean_const μ (mean (PMF.pure (a, s)) φ)
  | draw l f ih =>
    intro s h
    show mean μ (fun ω => mean (l.bind _) φ) = mean (l.bind _) φ
    simp only [mean_bind]
    rw [mean_comm]
    exact mean_congr _ fun b _ => ih b s h
  | ask x f ih =>
    intro s h
    show mean μ (fun ω => mean ((k ω x s).bind _) φ) = mean ((k₀ x s).bind _) φ
    simp only [mean_bind]
    rw [step x s h (fun ω r => mean (lawWith (k ω) (f r.1) r.2) φ) fun r ω ω' o => by rw [apart same grows _ _ o]]
    exact mean_congr _ fun r hr => ih r.1 r.2 (keeps x s h r hr)
/-- One cell of a uniform value is a fresh uniform value, for tests that read it in their first argument alone. -/
theorem cell {β : Type} [Fintype Ω] [Nonempty Ω] [Fintype β] [Nonempty β] (get : Ω → β) (set : Ω → β → Ω) (a : ∀ ω b, get (set ω b) = b)
    (c : ∀ ω b, set (set ω b) (get ω) = ω) (G : β → Ω → ℝ≥0∞) (h : ∀ b v ω, G b (set ω v) = G b ω) :
    mean (unif Ω) (fun ω => G (get ω) ω) = mean (unif β) fun b => mean (unif Ω) (G b) := by
  have inv : Involutive fun z : Ω × β => (set z.1 z.2, get z.1) := fun z => Prod.ext (c ..) (a ..)
  have := mean_unif_equiv inv.toPerm fun z => G (get z.1) z.1
  rw [mean_unif_prod, mean_unif_prod] at this
  simp only [mean_const, Involutive.coe_toPerm, a, h] at this
  rw [← this, mean_comm]

end RobustTables.Batch.Over.Early
