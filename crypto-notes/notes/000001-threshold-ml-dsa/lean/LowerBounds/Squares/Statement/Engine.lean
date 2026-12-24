import LowerBounds.Squares.Statement.Count
import LowerBounds.Squares.Statement.Leak

/-!
# The bound on squares for one pass

An engine over a field `F` with at most `m` hidden roots. The count and the leak join: the real triple of shift, shown
values and response on a pass is at least `κ (K/2 · ln (1 + Γ) - m ln 2)` from every simulated triple. As in `Leak`, this
distance includes the change that a pass makes to the distribution of the shift.

The number `m` counts cells with two values, under any distribution. It counts opened squares where each hidden sign
comes from one. Masks that multiply a value, and bits of a binary field, lie outside.
-/

noncomputable section

namespace LowerBounds.Squares

open MeasureTheory InformationTheory MvPolynomial
open scoped NNReal

/-- An engine that hides a nonce of `k` coordinates behind at most `m` roots whose squares are known. A run fixes the cells and the
shown values. The shown values fix the list of equations, the roots, the polynomials of the nonce and the way in which
residues are read as real numbers. -/
structure Engine (F Cell Run View : Type) [Field F] (k m : ℕ) where
  /-- The secret cells of a run. -/
  cells : Run → Cell → F
  /-- What a run shows. -/
  shown : Run → View
  /-- The shown values as equations in the cells. -/
  list : View → List (Shown F Cell)
  /-- The cells whose squares are shown. -/
  roots : View → Finset Cell
  /-- The nonce as polynomials in the cells. -/
  poly : View → Fin k → MvPolynomial Cell F
  /-- The real numbers that the residues stand for. -/
  lift : View → (Fin k → F) → Fin k → ℝ
  solves : ∀ r, Solves (list (shown r)) (cells r)
  few : ∀ v, (roots v).card ≤ m
  triangular : ∀ v, Triangular (AlgebraicClosure F) (roots v : Set Cell) (list v)
  squares : ∀ v, ∀ a ∈ roots v, ∃ s : F, (⟨X a ^ 2, s⟩ : Shown F Cell) ∈ list v
  pinned : ∀ v, (nonces (AlgebraicClosure F) (list v) (poly v)).Finite

/-- The real nonce of a run. -/
def Engine.nonce {F Cell Run View : Type} [Field F] {k m : ℕ} (E : Engine F Cell Run View k m) (r : Run) : Fin k → ℝ :=
  E.lift (E.shown r) (nonceAt (E.poly (E.shown r)) (E.cells r))

/-- Given what an engine shows, finitely many real nonces remain, and at most `2 ^ m`. -/
def EngineCountClaim : Prop :=
  ∀ (F Cell Run View : Type) [Field F] (k m : ℕ) (E : Engine F Cell Run View k m),
    (∀ v, (E.nonce '' {r | E.shown r = v}).Finite) ∧ FewNonces E.shown E.nonce (2 ^ m)

/-- **The bound on squares, for one pass.** The letters are those of `LeakClaim`. -/
def SquaresClaim : Prop :=
  ∀ (F Cell Run View : Type) [Field F] [Fintype Run] [MeasurableSpace Run] [DiscreteMeasurableSpace Run]
    [Fintype View] [MeasurableSpace View] [DiscreteMeasurableSpace View]
    (K m : ℕ) (E : Engine F Cell Run View K m) (P : Measure Run) [IsProbabilityMeasure P] (a Γ e : ℝ≥0),
    0 < a → 0 < Γ → 0 < e → (K : ℝ) * a ≤ ∫ r, ∑ i, E.nonce r i ^ 2 ∂P →
    ∀ (Ω : Measure (View × (Fin K → ℝ))) [IsProbabilityMeasure Ω],
      let h : ℝ := e * (1 + 1 / Γ)
      ENNReal.ofReal (h / (1 + h) * (K / 2 * Real.log (1 + Γ) - m * Real.log 2)) ≤
        klDiv (passDist P E.shown E.nonce (fun _ => a) (fun _ => a / Γ) (fun _ => e * a))
          ((normal fun _ => e * a).prod Ω)

end LowerBounds.Squares

end
