import Common.Tools.Coupled

/-!
# Couplings that know the end of the run

An adaptive adversary decides during a run whom it corrupts. To compare two hosts, split all runs
into *cells* by how they end, for example by the list of corrupted parties. For each cell the two
hosts may be coupled in a way that reads the cell. The second host itself does not depend on it,
so the chances add up over the cells with no loss.
-/

noncomputable section
namespace Adaptive.Cells
open Common
open scoped ENNReal

/-- **Cells.** `cell` and `cell'` name the cell of a last state, and `Open l s` says that a run at
the state `s` can still end in the cell `l` with a test that is not 0. For each `l` let the first states and each answer be
coupled along `Inv l` while `l` stays open. Then each test of the first run is at most a test of
the second that dominates it inside each cell. -/
def Claim : Prop :=
  ∀ (Q α σ τ I : Type) (R : Q → Type)
    (h : (x : Q) → σ → PMF (R x × σ)) (h' : (x : Q) → τ → PMF (R x × τ))
    (μ : PMF σ) (μ' : PMF τ) (cell : σ → I) (cell' : τ → I) (Open : I → σ → Prop)
    (Inv : I → σ → τ → Prop) (F : α × σ → ℝ≥0∞) (F' : α × τ → ℝ≥0∞),
    (∀ r, F r ≠ 0 → Open (cell r.2) r.2) →
    (∀ l x s, ¬ Open l s → ∀ r ∈ (h x s).support, ¬ Open l r.2) →
    (∀ l, Coupled (fun s t => ¬ Open l s ∨ Inv l s t) 1 0 μ μ') →
    (∀ l x s t, Open l s → Inv l s t →
      Coupled (fun r r' => ¬ Open l r.2 ∨ (r.1 = r'.1 ∧ Inv l r.2 r'.2)) 1 0 (h x s) (h' x t)) →
    (∀ r, F r ≤ 1) →
    (∀ a s t, Inv (cell s) s t → F (a, s) ≠ 0 → cell' t = cell s ∧ F (a, s) ≤ F' (a, t)) →
    ∀ p : Prog Q R α,
      mean (μ.bind (lawWith h p)) F ≤ mean (μ'.bind (lawWith h' p)) F'

end Adaptive.Cells
