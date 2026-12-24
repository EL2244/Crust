import Ml87.Glaze.Common.KeyOnly.Proof.GameSpec
import Ml87.Glaze.Common.Ladder.Proof.InterleaveSpec
-- A copy of `Common.KeyOnly.Statement.Stages`, cut to what is used here, with no constant changed. It reads ML-DSA-87 through its imports.
/-! # Stages between hosts

These are steps of the proof of `JointTest.Forges`, and no claim reads them. -/
noncomputable section
namespace Common.KeyOnly
open Classical Function Ladder
open scoped ENNReal
variable {Q α τ τ' : Type} {R : Q → Type}

/-- A host with a start and an event on the result and the last state. -/
structure Run (R : Q → Type) (α : Type) where
  (τ : Type) (host : (x : Q) → τ → PMF (R x × τ)) (start : τ) (event : α × τ → Prop)
/-- The probability of the event beside the environment `D`. -/
def Run.odds (H : Run R α) (D : Prog Q R α) : ℝ := ((lawWith H.host D H.start).toOuterMeasure {r | H.event r}).toReal
/-- For every environment, `Φ` bounds the first run by the second. -/
def Bounded (H H' : Run R α) (Φ : ℝ → ℝ) : Prop := ∀ D, H.odds D ≤ Φ (H'.odds D)
/-- Bounds by chains of stages stack. -/
def Stacks : Prop :=
  ∀ (Q α : Type) (R : Q → Type) (H H' H'' : Run R α) l l', (∀ s ∈ l, Stage.Ok s) →
    Bounded H H' (chain l) → Bounded H' H'' (chain l') → Bounded H H'' (chain (l ++ l'))

/-! ## Independent units -/
section Units
variable {ι ρ : Type} {U σ : ι → Type} {V : (i : ι) → U i → Type}
/-- A public program `route`, with a state of its own, answers each call by calls to independent units. -/
def routed (route : (x : Q) → ρ → Prog (Σ i, U i) (fun y => V y.1 y.2) (R x × ρ))
    (h : (i : ι) → (y : U i) → σ i → PMF (V i y × σ i)) (x : Q) (s : ρ × ((i : ι) → σ i)) : PMF (R x × ρ × ((i : ι) → σ i)) :=
  (lawWith (joint h) (route x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2)
end Units
end Common.KeyOnly
