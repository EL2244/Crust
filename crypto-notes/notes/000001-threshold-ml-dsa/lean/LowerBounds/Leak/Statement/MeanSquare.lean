import LowerBounds.Leak.Statement
/-! # The error of the mean, before rounding

The errors of different attempts are orthogonal, since each has mean 0 given all that came before. So their mean squares
add, and no bound on the size of the nonces is needed. -/
noncomputable section
namespace LowerBounds.Leak
open Common
open scoped NNReal

/-- The mean of `c* x / τ` over pairs `(c, x)`, at coefficient `i`. -/
def unrounded {ℓ : ℕ} (τ : ℕ) (V : List (Poly × Vec ℓ ℤ)) (i : Fin (ℓ * 256)) : ℝ :=
  ((V.map fun p => scale (conj p.1) p.2 i).sum : ℤ) / (τ * V.length : ℝ)

/-- **The mean square error.** With fair challenges of weight `τ`, a key of size at most `S` and nonces of mean square at
most `v`, the mean over `Q` attempts has mean square error at most `(v + 2 τ S²) / (τ Q)` at each coefficient. -/
def MeanSquare : Prop :=
  ∀ (ℓ τ Q S : ℕ) (v : ℝ≥0) (St α : Type) (P : Signer St α Poly) (st : St) (ν : PMF Poly) (y : α → Vec ℓ ℤ)
    (s : Vec ℓ ℤ) (i : Fin (ℓ * 256)), 0 < τ → 0 < Q → Fair ν → (∀ c ∈ ν.support, c ∈ Ball τ) → size s ≤ S →
    P.MeanSq y v →
    mean (P.run ν Q st) (fun L => ENNReal.ofReal ((unrounded τ (shown y s L) i - s i) ^ 2))
      ≤ ENNReal.ofReal ((v + 2 * τ * S ^ 2) / (τ * Q))

end LowerBounds.Leak
