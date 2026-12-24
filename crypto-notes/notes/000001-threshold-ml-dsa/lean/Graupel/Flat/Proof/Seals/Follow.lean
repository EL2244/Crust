import Graupel.Flat.Proof.Seals.Chain
import Graupel.Proof.UpTool
/-! # Flat Graupel: two hosts compared along a caller that keeps the order -/
noncomputable section
namespace Graupel.Flat
open Classical Finset Function Common Common.Hop
open scoped ENNReal
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {g : (z : Top) → z.Ans} {table : Table} {σ τ α : Type}

/-- A simulation whose relation reads the record. Each step may use that the request is allowed and the record sound. -/
theorem follows_le {H : (x : Op E) → σ → PMF (x.Reply × σ)} {H' : (x : Op E) → τ → PMF (x.Reply × τ)}
    {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞} (Rel : Record E → σ → τ → Prop)
    (step : ∀ x w s t (φ : _ → ℝ≥0∞) (φ' : _ → ℝ≥0∞), w.Sound F T N C g table → w.Allows F T N C g table x → Rel w s t →
      (∀ r s' t', Exact F g x r → Rel (w.note g table x r) s' t' → φ (r, s') ≤ φ' (r, t')) → avg (H x s) φ ≤ avg (H' x t) φ')
    (last : ∀ a w s t, w.Sound F T N C g table → Rel w s t → fin a s ≤ fin' a t) (p : Prog (Op E) Op.Reply α) :
    ∀ w s t, w.Sound F T N C g table → Follows F T N C g table p w → Rel w s t → val H fin p s ≤ val H' fin' p t := by
  induction p with
  | ret a => intro w s t k _ e; rw [val_ret, val_ret]; exact last a w s t k e
  | draw q f ih => intro w s t k u e; rw [val_draw, val_draw]; exact avg_le_avg fun b _ => ih b w s t k (u b) e
  | ask x f ih =>
    intro w s t k u e; rw [val_ask, val_ask]
    exact step x w s t _ _ k u.1 e fun r s' t' a b => ih r _ s' t' (k.note u.1 r) (u.2 r a) b
end Graupel.Flat
