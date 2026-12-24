import Rime.Estimates.Proof.ExpandA.Game
/-! # Suites 7 and 11: facts on ExpandA, and two terms -/
noncomputable section
namespace Rime.Estimates.Wide
open Classical Finset Function Common
/-- The two maps are inverse. fill keeps the places of the numbers under q, sets the values that RejNTTPoly reads, and can
be undone. A uniform stream runs out with probability at most 2^-1400. -/
def Facts : Prop := (LeftInverse intt ntt ∧ RightInverse intt ntt) ∧
  (∀ a (u : Full), taken (fill a u.1) = taken u.1 ∧ rej (fill a u.1) = a ∧ fill (rej u.1) (fill a u.1) = u.1) ∧
  (unif Stream).toOuterMeasure {x | (taken x).length < 256} ≤ .ofReal (1 / 2 ^ 1400)
/-- One use of hiding around x, on the streams of SHAKE128 that run out, with n calls of honest code. -/
def hidden (v : Gains) (n : ℕ) (x : ℝ) : ℝ := (√(x + v.hideE 1 n (1 / 2 ^ 1400)) + v.hideX 1 n (1 / 2 ^ 1400)) ^ 2
/-- The price of a released input whose challenge hash is 48 zero bytes. -/
def zero (ρ : Row) (v : Gains) (N : ℕ) : ℝ := max 0 (v.search 1 ((16 * ρ.K + 12) * (N + 2)) (1 / 2 ^ 384))

end Rime.Estimates.Wide
