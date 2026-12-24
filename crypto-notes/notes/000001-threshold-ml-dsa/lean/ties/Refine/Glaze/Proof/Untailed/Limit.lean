import Common.Laws
import Common.OracleGames.Statement.Base
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Topology.Order.LiminfLimsup
/-! # Runs under hosts that agree in the end -/
noncomputable section
namespace Refine.Glaze.Play
open Classical Filter Common MeasureTheory
open scoped ENNReal
variable {α β : Type}

theorem avg_liminf (P : PMF α) (φ : ℕ → α → ℝ≥0∞) : avg P (fun a => liminf (φ · a) atTop) ≤ liminf (fun n => avg P (φ n)) atTop := by
  let _ : MeasurableSpace α := ⊤
  simp only [avg, ← lintegral_count]
  refine le_trans (lintegral_mono fun a => le_of_eq ?_) (lintegral_liminf_le fun _ => measurable_from_top)
  exact Monotone.map_liminf_of_continuousAt (F := atTop) (f := (P a * ·)) (fun _ _ h => mul_le_mul_right h _) (φ · a)
    (ENNReal.continuous_const_mul (P.apply_ne_top a)).continuousAt
/-- The means under P n reach the mean under Q. -/
def Reach (P : ℕ → PMF α) (Q : PMF α) : Prop := ∀ (φ : ℕ → α → ℝ≥0∞) (ψ : α → ℝ≥0∞), (∀ a, ψ a ≤ liminf (φ · a) atTop) →
  avg Q ψ ≤ liminf (fun n => avg (P n) (φ n)) atTop
theorem avg_le' {P : PMF α} {x y : α → ℝ≥0∞} (h : ∀ a, x a ≤ y a) : avg P x ≤ avg P y := ENNReal.tsum_le_tsum fun a => mul_le_mul_right (h a) _
theorem Reach.late {P : ℕ → PMF α} {Q} (h : ∀ᶠ n in atTop, P n = Q) : Reach P Q := fun φ _ l =>
  ((avg_le' l).trans (avg_liminf Q φ)).trans (liminf_congr (h.mono fun n e => by rw [e])).le
theorem Reach.bind {P : ℕ → PMF α} {Q} (h : Reach P Q) {f : ℕ → α → PMF β} {g : α → PMF β} (k : ∀ a, Reach (f · a) (g a)) :
    Reach (fun n => (P n).bind (f n)) (Q.bind g) := fun φ ψ l => by
  simp only [avg_bind]
  exact h _ _ fun a => k a φ ψ l
theorem Reach.run {Q σ : Type} {R : Q → Type} {H : ℕ → (x : Q) → σ → PMF (R x × σ)} {H' : (x : Q) → σ → PMF (R x × σ)}
    (h : ∀ x s, Reach (H · x s) (H' x s)) (p : Prog Q R α) : ∀ s, Reach (fun n => lawWith (H n) p s) (lawWith H' p s) := by
  induction p with
  | ret a => exact fun _ => .late (.of_forall fun _ => rfl)
  | draw d k ih => exact fun s => (Reach.late (P := fun _ => d) (.of_forall fun _ => rfl)).bind fun b => ih b s
  | ask x k ih => exact fun s => (h x s).bind fun r => ih r.1 r.2
theorem Reach.at {P : ℕ → PMF α} {Q} (h : Reach P Q) (a : α) : Q a ≤ liminf (P · a) atTop := by
  have e (R : PMF α) : avg R (fun b => if b = a then 1 else 0) = R a := by
    rw [avg, tsum_eq_single a fun b hb => by rw [if_neg hb, mul_zero], if_pos rfl, mul_one]
  have := h (fun _ b => if b = a then 1 else 0) (fun b => if b = a then 1 else 0) fun _ => by rw [liminf_const]
  rwa [e, funext fun n => e (P n)] at this

end Refine.Glaze.Play
