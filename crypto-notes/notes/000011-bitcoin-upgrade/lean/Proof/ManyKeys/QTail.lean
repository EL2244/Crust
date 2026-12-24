import Proof.ManyKeys.QRuns
/-! Flags, classical endings, and forgetting part of the state. -/
open ENNReal Matrix Sylvanite Sylvanite.Quantum Classical
noncomputable section
namespace Upgrade.ManyKeys
open Run
variable {Q Y σ τ α β : Type} {R : Q → Type} {RY : Y → Type} {M : Reg Q} {step : σ → ∀ y, RY y → σ}
  {O : σ → ∀ q, R q} {ans : σ → ∀ y, RY y}

/-- The state with a flag that a bad classical call raises. -/
def flag (step : σ → ∀ y, RY y → σ) (bad : σ → Y → Prop) (p : σ × Prop) (y : Y) (a : RY y) : σ × Prop :=
  (step p.1 y a, p.2 ∨ bad p.1 y)

theorem tot_flag (bad : σ → Y → Prop) (fd : α → σ → ℝ≥0∞) (fq fc) (A : Prog R M Y RY α) (p : σ × Prop) (ψ) :
    tot (world (flag step bad) (fun p => O p.1) fun p => ans p.1) (fun a p => fd a p.1) (fun p => fq p.1) (fun p => fc p.1) A p ψ =
      tot (world step O ans) fd fq fc A p.1 ψ := by
  induction A generalizing p ψ with
  | pure a => rfl
  | sample p k ih => simp only [tot, ih]
  | query x k ih => rcases x with (J | q) | y <;> simp only [tot, ih] <;> rfl

/-- A classical program as a quantum one. -/
abbrev plain (c : Comp Y RY α) : Prog R M Y RY α := c.subst fun c => Comp.ask (R := SumR OpR RY) (.inr c)

theorem fin_plain (F : α → σ → ℝ≥0∞) (c : Comp Y RY α) (s ψ) :
    fin (world step O ans) F (plain (M := M) c) s ψ = ev step ans c s (fun o => F o.1 o.2) * nsq ψ := by
  induction c generalizing s with
  | pure a => rw [ev_pure]; rfl
  | sample p k ih => rw [ev_sample, ← ex_mul_const]; exact ex_congr _ fun b _ => ih b s
  | query y k ih =>
    rw [ev_query, ← ih]
    change (0 : ℝ≥0∞) * nsq ψ + fin (world step O ans) F (plain (k (ans s y))) (step s y (ans s y)) ψ = _
    rw [zero_mul, zero_add]
theorem fin_bind (F : β → σ → ℝ≥0∞) (A : Prog R M Y RY α) (f : α → Comp Y RY β) (s ψ) :
    fin (world step O ans) F (A >>= fun a => plain (f a)) s ψ =
      fin (world step O ans) (fun a s => ev step ans (f a) s fun o => F o.1 o.2) A s ψ := by
  induction A generalizing s ψ with
  | pure a => exact fin_plain ..
  | sample p k ih => exact ex_congr _ fun b _ => ih b s ψ
  | query x k ih =>
    rcases x with (J | q) | y
    · exact Finset.sum_congr rfl fun i _ => ih i s _
    · exact congrArg _ (ih () s _)
    · exact congrArg _ (ih _ _ _)

/-- Two worlds that agree until nothing more is charged in the first. -/
theorem fin_until {ans' : σ → ∀ y, RY y} {F G : α → σ → ℝ≥0∞} (dead : σ → Prop) (stay : ∀ s y a, dead s → dead (step s y a))
    (zero : ∀ a s, dead s → F a s = 0) (le : ∀ a s, F a s ≤ G a s)
    (same : ∀ s y, ¬ dead (step s y (ans s y)) → ans s y = ans' s y) (A : Prog R M Y RY α) (s ψ) :
    fin (world step O ans) F A s ψ ≤ fin (world step O ans') G A s ψ := by
  induction A generalizing s ψ with
  | pure a => exact mul_le_mul_left (le a s) _
  | sample p k ih => exact ex_le _ fun b => ih b s ψ
  | query x k ih =>
    rcases x with (J | q) | y
    · exact Finset.sum_le_sum fun i _ => ih i s _
    · exact add_le_add_right (ih () s _) _
    · refine add_le_add_right ?_ _
      by_cases d : dead (step s y (ans s y))
      · exact ((tot_mono dead (fun y s h => stay s y _ h) (fd' := 0) (fq' := 0) (fc' := 0) (fun a s h => (zero a s h).le)
          (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl) _ d ψ).trans (fin_zero ..).le).trans zero_le
      · simp only [world, ← same s y d]; exact ih _ _ _

theorem ev_map (f : τ → σ) {step' : τ → ∀ y, RY y → τ} {ans' : τ → ∀ y, RY y} (ha : ∀ t, ans' t = ans (f t))
    (hs : ∀ t y a, f (step' t y a) = step (f t) y a) (F : α × σ → ℝ≥0∞) (c : Comp Y RY α) (t : τ) :
    ev step' ans' c t (fun o => F (o.1, f o.2)) = ev step ans c (f t) F := by
  induction c generalizing t with
  | pure a => simp only [ev_pure]
  | sample p k ih => simp only [ev_sample, ih]
  | query y k ih => simp only [ev_query, ih, hs, ha]
end Upgrade.ManyKeys
