import Mathlib
/-! # Adaptive hints come from one noisy copy

A caller asks for hints `u = C s + noise` on a secret `s`. It picks each matrix `C` and each covariance `Γ` from all that it has
seen, before the noise is drawn. A ledger adds up the precisions `Cᵀ Γ⁻¹ C`, and a call that would pass the budget is refused.
All of this can be played from one copy `h = s + N(0, P₀⁻¹)`, for any `P₀` above the budget, with exactly the same distribution.
The proof of Whiteout uses a longer form, with discrete noise and with hints that are drawn, kept hidden and given back. -/
noncomputable section
namespace AdaptiveHints
open MeasureTheory ProbabilityTheory Matrix Classical
variable {ι κ X : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [MeasurableSpace X]

abbrev Vector (ι : Type) := EuclideanSpace ℝ ι
/-- One call. `X` is the caller's view, which `out` moves on a hint and `refuse` on a refusal. -/
structure Move (ι κ X : Type) [Fintype κ] [MeasurableSpace X] where
  (C : X → Matrix κ ι ℝ) (Γ : X → Matrix κ κ ℝ)
  (hC : ∀ i j, Measurable fun x => C x i j) (hΓ : ∀ i j, Measurable fun x => Γ x i j)
  (out : Kernel (X × Vector κ) X) (refuse : Kernel X X)
  (markov_out : IsMarkovKernel out) (markov_refuse : IsMarkovKernel refuse)
/-- The view and the ledger. -/
abbrev State (ι X : Type) := X × (ι → ι → ℝ)
variable (m : Move ι κ X) (B P₀ : Matrix ι ι ℝ)
/-- The ledger after the call. -/
def Move.next (h : State ι X) : Matrix ι ι ℝ := of h.2 + (m.C h.1)ᵀ * (m.Γ h.1)⁻¹ * m.C h.1
def Move.Fits (h : State ι X) : Prop := (m.Γ h.1).PosDef ∧ (B - m.next h).PosSemidef
def Move.accept (h : State ι X) (u : Vector κ) : Measure (State ι X) := (m.out (h.1, u)).map fun x => (x, of.symm (m.next h))
def Move.reject (h : State ι X) : Measure (State ι X) := (m.refuse h.1).map fun x => (x, h.2)

/-- The real call draws `u` from `N(C s, Γ)`. -/
def Move.real (s : Vector ι) (h : State ι X) : Measure (State ι X) :=
  if m.Fits B h then (multivariateGaussian (toEuclideanLin (m.C h.1) s) (m.Γ h.1)).bind (m.accept h) else m.reject h
/-- The simulated call holds `V`, of law `N(P s, P)` for the precision `P` that is left. It draws `u` from
`N(C P⁻¹ V, Γ - C P⁻¹ Cᵀ)` and takes `Cᵀ Γ⁻¹ u` out of `V`. It does not read `s`. -/
def Move.sim (y : State ι X × Vector ι) : Measure (State ι X × Vector ι) :=
  let C := m.C y.1.1; let Γ := m.Γ y.1.1; let P := P₀ - of y.1.2
  if m.Fits B y.1 then (multivariateGaussian (toEuclideanLin (C * P⁻¹) y.2) (Γ - C * P⁻¹ * Cᵀ)).bind fun u =>
    (m.accept y.1 u).map fun h => (h, y.2 - toEuclideanLin (Cᵀ * Γ⁻¹) u)
  else (m.reject y.1).map fun h => (h, y.2)
/-- `n` steps of a chain. -/
def chain {Y : Type} [MeasurableSpace Y] (step : ℕ → Y → Measure Y) (start : Measure Y) : ℕ → Measure Y
  | 0 => start
  | n + 1 => (chain step start n).bind (step n)

/-- **Adaptive hints.** -/
def FromOneCopy : Prop := ∀ (ι κ X : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] [MeasurableSpace X]
  (m : ℕ → Move ι κ X) (B P₀ : Matrix ι ι ℝ) (ν : Measure X) [IsProbabilityMeasure ν] (s : Vector ι) (n : ℕ),
  B.PosSemidef → (P₀ - B).PosDef →
  (chain (fun n => (m n).sim B P₀)
    ((ν.prod (multivariateGaussian s P₀⁻¹)).map fun p => ((p.1, 0), toEuclideanLin P₀ p.2)) n).map Prod.fst =
  chain (fun n => (m n).real B s) (ν.map fun x => (x, 0)) n
end AdaptiveHints
