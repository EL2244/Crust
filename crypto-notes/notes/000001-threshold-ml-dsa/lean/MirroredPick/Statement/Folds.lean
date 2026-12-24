import Common.Dist
import MirroredPick.Statement.Prime
/-! # The mirrored pick: covers and folds

A *cover* puts masks on values that may open only after true openings. Its vector holds a check on earlier openings and
one travelling value for each two openings of the round. A fold turns the whole vector into masks, and keys by value turn
six coordinates into the mask of one value. The *release* is the cover of the seeds that open the response. This file
states the algebra and the chances of covers and folds.

* `TrueVector` is completeness: with true openings and true reports the vector is zero.
* `FalseVector` serves folds: after a false opening the vector is zero with chance at most `P^-2 + P^-4`.
* `FalsePlace` serves keys by value, which take one guess at `Δ` for the check and one for each travelling place.
* `Fold`: a zero vector gives zero masks, and any other vector gives uniform masks, on `w + d - 1` points.
* `Keys`: keys by value hide each value whose own coordinates are not all zero.

**Model.** One vector, with a key `Δ`, a mask `φ` and weights that are drawn for it. Shares are summed: the adversary sees
the sums and reports what it likes. The errors of earlier openings and the true openings of the round are fixed before key, mask and weights. A release is the same game,
and an odd opening is a pair whose second value and error are zero.

**Left out.** One `Δ` for all vectors of a pool, the union over hash calls (`P^-4` is the chance for one draw of weights),
the fold from shared products (it is linear in them), what stays open beside a false report, and a nonce followed through its rounds. -/
noncomputable section
namespace MirroredPick
open Classical Finset Common
open scoped ENNReal

/-- The field of `P²` elements, as pairs `a + b ω` with `ω² = 3`. -/
abbrev Ext : Type := QuadraticAlgebra (ZMod P) 3 0

instance : Fintype Ext := .ofEquiv _ (QuadraticAlgebra.equivProd 3 0).symm

/-- Two openings as one element `y + ω y'`. The protocol takes `ω² = 3`, and `ω` is an argument for the sake of a control. -/
def pair (ω : Ext) (y : ZMod P × ZMod P) : Ext := .C y.1 + ω * .C y.2

/-- The places of a vector: two sums of the check and `p` travelling values. -/
abbrev Places (p : ℕ) : Type := Fin 2 ⊕ Fin p

variable {m p : ℕ}

/-- What opens under `φ`: the check, which is `Δ` times two weighted sums of the errors `e` of earlier openings, and the
travelling values `Δ (y + ω y')` of the true openings `y` of this round. -/
def covered (ω Δ : Ext) (γ : Fin 2 → Fin m → Ext) (e : Fin m → ZMod P) (y : Fin p → ZMod P × ZMod P) : Places p → Ext
  | .inl j => Δ * ∑ i, γ j i * .C (e i)
  | .inr i => Δ * pair ω (y i)

/-- The vector: `φ` plus the reports, less `Δ` times the reported openings in the travelling places. -/
def vector (ω Δ : Ext) (φ report : Places p → Ext) (y' : Fin p → ZMod P × ZMod P) : Places p → Ext
  | .inl j => φ (.inl j) + report (.inl j)
  | .inr i => φ (.inr i) + report (.inr i) - Δ * pair ω (y' i)

/-- One cover. The adversary sees the weights and the masked sums, and names the reports on them and on the openings `y`.
The result is the vector with the reported openings. -/
def cover (ω : Ext) (e : Fin m → ZMod P) (y : Fin p → ZMod P × ZMod P)
    (adversary : (Fin 2 → Fin m → Ext) → (Places p → Ext) → PMF ((Places p → Ext) × (Fin p → ZMod P × ZMod P))) :
    PMF ((Places p → Ext) × (Fin p → ZMod P × ZMod P)) := do
  let Δ ← unif Ext
  let φ ← unif (Places p → Ext)
  let γ ← unif (Fin 2 → Fin m → Ext)
  let r ← adversary γ (covered ω Δ γ e y - φ)
  pure (vector ω Δ φ r.1 r.2, r.2)

/-- The `d = 4 + 2p` coordinates that a fold reads. -/
def coords (x : Places p → Ext) (k : Fin ((2 + p) * 2)) : ZMod P :=
  let z := x (finSumFinEquiv.symm k.divNat)
  if k.modNat = 0 then z.re else z.im

/-- The six coordinates that the keys of a value read: four of the check, and two of the place `i` that holds its opening. -/
def own (x : Places p → Ext) (i : Fin p) : Fin 6 → ZMod P :=
  ![(x (.inl 0)).re, (x (.inl 0)).im, (x (.inl 1)).re, (x (.inl 1)).im, (x (.inr i)).re, (x (.inr i)).im]

/-- **True openings.** With no earlier error, true reports and true openings, the vector is zero. -/
def TrueVector : Prop := ∀ (m p : ℕ) (Δ : Ext) (φ : Places p → Ext) (γ : Fin 2 → Fin m → Ext) (y : Fin p → ZMod P × ZMod P),
  vector .omega Δ φ (covered .omega Δ γ 0 y - φ) y = 0

/-- **A false opening, under a fold.** Some opening is false while all coordinates are zero with chance at most
`P^-2 + P^-4`, and at most `P^-2` if only openings of this round can be false. -/
def FalseVector : Prop := ∀ (m p : ℕ) (e : Fin m → ZMod P) (y : Fin p → ZMod P × ZMod P) adversary,
  (cover .omega e y adversary).toOuterMeasure {z | (e ≠ 0 ∨ z.2 ≠ y) ∧ coords z.1 = 0} ≤
    (P : ℝ≥0∞)⁻¹ ^ 2 + if e = 0 then 0 else (P : ℝ≥0∞)⁻¹ ^ 4

/-- **A false opening, under keys.** For some place, an earlier opening or one at this place is false while its six
coordinates are zero, with chance at most `(p + 1) P^-2 + P^-4`, and at most `p P^-2` with no earlier error. -/
def FalsePlace : Prop := ∀ (m p : ℕ) (e : Fin m → ZMod P) (y : Fin p → ZMod P × ZMod P) adversary,
  (cover .omega e y adversary).toOuterMeasure {z | ∃ i, (e ≠ 0 ∨ z.2 i ≠ y i) ∧ own z.1 i = 0} ≤
    p * (P : ℝ≥0∞)⁻¹ ^ 2 + if e = 0 then 0 else (P : ℝ≥0∞)⁻¹ ^ 2 + (P : ℝ≥0∞)⁻¹ ^ 4

/-- A vector of `d` coordinates, read as a polynomial at the point `j`. -/
def atPoint {d : ℕ} (x : Fin d → ZMod P) (j : ℕ) : ZMod P := ∑ i, x i * (j : ZMod P) ^ i.val

/-- The masks of `c` lists of `w` values on the points `1, …, n`. Each point has a uniform key for each list, each value of
the polynomial meets its key, and the matrix `(j^(i-1))` folds the products. -/
def masks (c w n : ℕ) {d : ℕ} (x : Fin d → ZMod P) : PMF (Fin c → Fin w → ZMod P) := do
  let key ← unif (Fin c → Fin n → ZMod P)
  pure fun l i => ∑ j, ((j.val + 1 : ℕ) : ZMod P) ^ i.val * (key l j * atPoint x (j.val + 1))

/-- **The fold.** On `w + d - 1` points the masks are zero for the zero vector, and uniform together for any other. A
cover has `c = 1` list, and the release has `c = 3` lists of `w = T`. -/
def Fold : Prop := ∀ c w d, w + d ≤ P → ∀ x : Fin d → ZMod P,
  masks c w (w + d - 1) x = if x = 0 then pure 0 else unif _

/-- Keys by value: each of `w` values has six uniform keys of its own, on the six coordinates `x v` that it reads. -/
def keyed {w : ℕ} (x : Fin w → Fin 6 → ZMod P) : PMF (Fin w → ZMod P) := do
  let key ← unif (Fin w → Fin 6 → ZMod P)
  pure fun v => ∑ i, key v i * x v i

/-- **Keys by value.** The masks are independent. One is zero if its coordinates are all zero, and uniform otherwise. -/
def Keys : Prop := ∀ (w : ℕ) (x : Fin w → Fin 6 → ZMod P),
  keyed x = each w fun v => if x v = 0 then pure 0 else unif (ZMod P)

end MirroredPick
