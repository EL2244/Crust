import LowerBounds.Reductions.Statement.Shown
/-! # The mass that a public test leaves near the edge

A design opens each coefficient of the response under a short mask and tests the opened values in public. Near the edge of
the stock signer's range, the test cannot tell on which side the true value lies. The claim bounds the mass near the edge by
a term for safe values and a term for values that cross. It forces a trade if the first term lies below `p` times the stock mass
there, for the pass rate `p`. With `a = 8/q`, the spread of a wrapped response, this is `W p > 1.002`. If passes spread evenly over
the opened values, `a` is near `p / (2 e)`, and `W = 2` is enough. Opened values that cluster can escape the trade. Three steps
are outside Lean, in sections 1 and 2 of `proofs/lower-bounds/plain-edges.md`: from statistical distance to the mass near the edge, from real masks to the ideal ones here (uniform, and
independent of all that the test reads), which takes one test for each coefficient under MLWE on four columns, and the hardness of the strong game
against a verifier whose bound on the response is wider by `W`. That game takes MSIS at `2 (γ₁ - β - 1) + W`, above ML-DSA-65's own
instance, and `W ≤ 200,390` for SelfTargetMSIS. -/
noncomputable section
namespace LowerBounds.Reductions
open Common
open scoped ENNReal

/-- The public view of an attempt, the `n` opened values in it, the test, and the least value of a mask. -/
structure Masked (View : Type) (n : ℕ) where
  view : PMF View
  opened : View → Fin n → ℤ
  passes : View → Prop
  lo : ℤ
/-- The view and the response: each opened value less its mask, which is uniform on `W` neighbouring integers. -/
def Masked.attempt {View : Type} {n : ℕ} (X : Masked View n) (W : ℕ) [NeZero W] : PMF (View × (Fin n → ℤ)) :=
  X.view.bind fun v => (unif (Fin n → Fin W)).map fun m => (v, fun i => X.opened v i - (X.lo + m i))

/-- Let each opened value take each integer on a pass with probability at most `a`, and let the masks be short against the edge `e`.
The chance of a pass with a coefficient within `j` of the edge is at most `n ((j + 1)(j + 2) a / W + (j + 1) out)`, where
`out` is the chance of a pass with a coefficient beyond the edge. -/
def EdgeMass : Prop :=
  ∀ (View : Type) (n W : ℕ) [NeZero W] (X : Masked View n) (e j : ℕ) (a : ℝ≥0∞), W + 2 * j ≤ 2 * e →
    (∀ i x, chance X.view (fun v => X.passes v ∧ X.opened v i = x) ≤ a) →
    chance (X.attempt W) (fun (v, z) => X.passes v ∧ ∃ i, e - j ≤ (z i).natAbs ∧ (z i).natAbs ≤ e) ≤
      n * ((j + 1) * (j + 2) * a / W + (j + 1) * chance (X.attempt W) fun (v, z) => X.passes v ∧ ∃ i, e < (z i).natAbs)

end LowerBounds.Reductions
