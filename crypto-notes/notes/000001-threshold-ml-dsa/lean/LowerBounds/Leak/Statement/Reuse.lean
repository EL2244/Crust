import Common.Dist
/-! # Preprocessing that two sessions share

Let two sessions draw on one piece of preprocessing, so that their nonces `y₁` and `y₂` are dependent. Let each session run
its own test, and let each accepted response alone be free of the key. The pair of responses still carries the ratio of
the joint mass of the nonces to the product of their single masses, taken at a point that the key shifts. -/
noncomputable section
namespace LowerBounds.Leak
open Classical Common
open scoped ENNReal
variable {Y : Type} [AddCommGroup Y]

/-- The chance that one session accepts and shows `z = y + u`, where `u` is the challenge times the key, `y` is drawn from
`p`, and `a y` is the chance that the test accepts. -/
def shownOnce (p : PMF Y) (a : Y → ℝ≥0∞) (u z : Y) : ℝ≥0∞ := mean p fun y => if y + u = z then a y else 0

/-- The chance that both sessions accept and show `z₁` and `z₂`, where the tests toss their own coins. -/
def shownTwice (p : PMF (Y × Y)) (a1 a2 : Y → ℝ≥0∞) (u1 u2 z1 z2 : Y) : ℝ≥0∞ :=
  mean p fun y => if y.1 + u1 = z1 ∧ y.2 + u2 = z2 then a1 y.1 * a2 y.2 else 0

/-- **The pair.** Its mass is the product of the two single masses and the ratio `p₁₂ / (p₁ p₂)` at `(z₁ - u₁, z₂ - u₂)`. If
the tests are key-free, the single masses do not depend on the key, and the ratio is all that the pair shows of it. This
is an identity. It shows a leak only where the ratio changes under the shift, as in the next claim. -/
def Reuse : Prop :=
  ∀ (Y : Type) [AddCommGroup Y] (p : PMF (Y × Y)) (a1 a2 : Y → ℝ≥0∞) (u1 u2 z1 z2 : Y),
    shownTwice p a1 a2 u1 u2 z1 z2 =
      shownOnce (p.map Prod.fst) a1 u1 z1 * shownOnce (p.map Prod.snd) a2 u2 z2 *
        (p (z1 - u1, z2 - u2) / (p.map Prod.fst (z1 - u1) * p.map Prod.snd (z2 - u2)))

/-- Two nonces, each the sum of a shared fair bit and a fair bit of its own. -/
def bits : PMF (ℤ × ℤ) := do
  let x ← interval 0 1
  let x1 ← interval 0 1
  let x2 ← interval 0 1
  pure (x1 + x, x2 + x)
/-- Rejection sampling for a shift `u` of 0 or 1: show a response in `{1, 2}`, and halve the chance at the likeliest nonce. -/
def halve (u y : ℤ) : ℝ≥0∞ := if y = 1 then 1 / 2 else if y + u = 1 ∨ y + u = 2 then 1 else 0

/-- **A leak in pairs.** Each response alone has mass 1/4 at 1 and at 2, under both keys. The pair `(1, 1)` has mass 1/16
under the key 0 and 1/8 under the key 1. -/
def ReuseLeaks : Prop :=
  (∀ u z : ℤ, u = 0 ∨ u = 1 →
    shownOnce (bits.map Prod.fst) (halve u) u z = (if z = 1 ∨ z = 2 then 1 / 4 else 0) ∧
    shownOnce (bits.map Prod.snd) (halve u) u z = (if z = 1 ∨ z = 2 then 1 / 4 else 0)) ∧
  shownTwice bits (halve 0) (halve 0) 0 0 1 1 = 1 / 16 ∧ shownTwice bits (halve 1) (halve 1) 1 1 1 1 = 1 / 8

/-- Two nonces that share a narrow uniform part `x` and add wide uniform parts of their own. -/
def boxes (wide narrow : ℕ) : PMF (ℤ × ℤ) := do
  let x ← interval (-narrow) (2 * narrow)
  let x1 ← interval (-wide) (2 * wide)
  let x2 ← interval (-wide) (2 * wide)
  pure (x1 + x, x2 + x)

/-- **A way out.** With uniform parts, shifts of size at most `r` and tests that accept responses of size at most
`wide - narrow - r`, the accepted pair is uniform, whatever the shifts are, though the nonces are dependent.
The claim is for one coefficient, two sessions and the case that both accept. The shared part does none of the hiding, and
it lowers the pass rate. -/
def ReuseBoxes : Prop :=
  ∀ (wide narrow r : ℕ) (u1 u2 z1 z2 : ℤ), |u1| ≤ r → |u2| ≤ r →
    let test (u y : ℤ) : ℝ≥0∞ := if |y + u| + narrow + r ≤ wide then 1 else 0
    shownTwice (boxes wide narrow) (test u1) (test u2) u1 u2 z1 z2 =
      if |z1| + narrow + r ≤ wide ∧ |z2| + narrow + r ≤ wide then 1 / (2 * wide + 1 : ℝ≥0∞) ^ 2 else 0

end LowerBounds.Leak
