import LowerBounds.Reject.Check.Statement
/-! # Boxes: equal widths are best

Each party draws its nonce piece uniformly from a box, as
FIPS 204 does, and the parties may choose different widths. Does a mix of wide and narrow boxes pass more often than
boxes of one width? Over the reals it does not, when the key parts have one size.

The argument runs over the reals, where any width can be chosen. Uniform reals on `[-x_j, x_j]` model the part of each
box that a key-free test may keep (its *inner* box), and `β = 49 η` is the largest shift. Move two widths toward each
other while keeping their product. The outer boxes, of half-width `x_j + β`, then have a smaller product, and the sum of
the two uniforms is more concentrated around 0, so the sum of all `T` is too. A few such moves reach equal widths. The
integer model of FIPS 204 lies under the real one once the bound grows by `T`, since each integer value is the corner of
a unit cube of reals.

* `EqualWidthsBest`: the real factor does not fall when every width is replaced by the geometric mean of all widths.
* `BoxBelowReal`: the integer factor at any common shift is at most the real factor at the bound `524091 + T`.
* `BoxEqualWidths`: so an exactly key-free test whose passes verify passes at most as often as equal real widths allow.
* `BoxErrorEqualWidths`: the same with an error, at the shift that key parts of mass `π` reach.

The class is that of `LowerBounds.Reject.Statement`. The data are independent of the states, so they hold neither the
commitment nor the public key, the challenge does not depend on the nonce, and only `z` is tested. -/
noncomputable section
namespace LowerBounds.Reject.Widths
open LowerBounds.Reject LowerBounds.Reject.Check MeasureTheory Finset Common
open scoped ENNReal

/-- The factor of one coefficient over the reals. Value `j` is uniform on `[-(x_j + β), x_j + β]`, and the factor is the
chance that each value lies `β` inside its interval (in `[-x_j, x_j]`) and that the sum lies strictly within `r`: the
volume of the inner box cut by the slab `|Σ w| < r`, over the volume of the outer box. -/
def realFactor {T : ℕ} (β : ℝ) (x : Fin T → ℝ) (r : ℝ) : ℝ :=
  (∏ j, (2 * (x j + β))⁻¹) * (volume {w : Fin T → ℝ | (∀ j, |w j| ≤ x j) ∧ |∑ j, w j| < r}).toReal

/-- The geometric mean of the widths. -/
def geoMean {T : ℕ} (x : Fin T → ℝ) : ℝ := (∏ j, x j) ^ ((T : ℝ)⁻¹)

/-- **Equal widths are best.** For key parts of one size, and any bound `r`, replacing each inner half-width by the
geometric mean of all of them does not lower the real factor. -/
def EqualWidthsBest : Prop :=
  ∀ (T : ℕ) (β r : ℝ) (x : Fin T → ℝ), 0 ≤ β → (∀ j, 0 < x j) →
    realFactor β x r ≤ realFactor β (fun _ : Fin T => geoMean x) r

/-- **The integer factor lies under the real one.** For half-widths `a_j` above a common shift `b`, the integer factor
of one coefficient is at most the real factor with inner half-widths `a_j - b`, at the verifier's bound `524091`
widened by `T`. -/
def BoxBelowReal : Prop :=
  ∀ (T : ℕ) (a : Fin T → ℕ) (b : ℕ), (∀ j, b < a j) →
    (boxFactorAt a fun _ => b).toReal ≤ realFactor b (fun j => (a j : ℝ) - b) (524091 + T)

/-- The real factor of `T` equal inner half-widths, each the geometric mean of the `a_j - b`, at the bound
`524091 + T`. -/
def equalFactor {T : ℕ} (a : Fin T → ℕ) (b : ℕ) : ℝ :=
  realFactor b (fun _ : Fin T => geoMean fun j => (a j : ℝ) - b) (524091 + T)

/-- **Equal widths are best for boxes.** Let all key parts have one size `η`, and let the half-widths be any above the
shift `49 η` (a box that is no wider keeps nothing, by `BoxExact`). An exactly key-free test whose passes verify
passes with chance at most the factor of equal widths, to the power 1,280. -/
def BoxEqualWidths : Prop :=
  ∀ (T : ℕ) c (κ : Fin T → PMF (Vec 5 ℤ)) (η : ℕ) (a : Fin T → ℕ) (acc : (Fin T → Vec 5 ℤ × Vec 5 ℤ) → ℝ≥0∞),
    IsChallenge c → (∀ j, HasSize (κ j) η) → (∀ j, 49 * η < a j) → (∀ x, acc x ≤ 1) →
    KeyFree (fun j => boxParty c (κ j) (a j)) acc → Lands (fun j => boxParty c (κ j) (a j)) acc Verifies →
    (passRate (fun j => boxParty c (κ j) (a j)) acc).toReal ≤ equalFactor a (49 * η) ^ 1280

/-- **The same with an error.** In a game of boxes with an error `ε` and the verifier's check, whose shifts reach one
`b` below all half-widths with mass `π`, the pass rate `p` has `p (1 - 2 ε T (1 + 1/π))` at most the factor of equal
widths at the shift `b`, to the power 1,280. -/
def BoxErrorEqualWidths : Prop :=
  ∀ (D : Type) (T : ℕ) (g : Game D (Vec 5 ℤ) (Vec 5 ℤ) (Vec 5 ℤ) T) (a : Fin T → ℕ) (b : ℕ) (π ε : ℝ≥0∞),
    Boxes g a (fun _ => b) π ε → (∀ j, b < a j) →
    (g.pass * (1 - 2 * ε * T * (1 + π⁻¹))).toReal ≤ equalFactor a b ^ 1280

end LowerBounds.Reject.Widths
