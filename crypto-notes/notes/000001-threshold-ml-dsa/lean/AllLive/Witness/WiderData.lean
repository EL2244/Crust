import AllLive.Witness.SharpTailsNum
import AllLive.Witness.SharpSumAbel
/-! # The stock row for 3 of 5 with more honest parties: the form of the data and of their checks -/
namespace AllLive.Witness

/-- An envelope of the deviation after smoothing by the variance `v`: a lower bound on `√v`, the number of cells on each
side, a lower bound on the normal density's factor, a bound on the curvature, and the steps in units of `10^-7`. -/
structure Smooth where (v slo : ℚ) (K : ℕ) (clo M : ℚ) (D : List ℕ)
def needWide (i : ℕ) : ℕ := max (i - 199) (198 - i)
def Smooth.grid (e : Smooth) : List ℚ :=
  fBounds e.K (massTab S60 (1 / (800 * e.v)) 30 e.K) e.clo (geoTab S60 (-10 * B0 + B0 ^ 2 * (1 - e.v) / 2) (B0 / 20) 30 401) plo phi
def coversOk (a : List ℚ) (D : List ℕ) (M : ℚ) : Bool :=
  (List.range 396).all fun j => let i := j + 1
    max (a.getD i 0) (a.getD (i + 1) 0) + M / 3200 + 4 / 10 ^ 10 ≤ (lvl D (needWide i) : ℚ) / 10 ^ 7
/-- The conditions on the numbers, and the check on the grid. -/
def Smooth.Ok (e : Smooth) : Prop := (44 / 100 ≤ e.slo ∧ e.slo ^ 2 ≤ e.v ∧ e.v < 1 ∧ 2 * (1 / (800 * e.v)) * e.K ≤ 3 / 5 ∧ 0 ≤ e.clo ∧
    e.clo ^ 2 * (400 * e.v * (628318531 / 10 ^ 8)) ≤ 1 ∧
    34 / 10 * (B0 ^ 2 + 2 * B0 * (134 / 100 * (4 / 10 / e.slo)) + 134 / 100 * (243 / 1000 / e.v)) ≤ e.M ∧ Rising e.D) ∧
  coversOk e.grid e.D e.M = true
instance (e : Smooth) : Decidable e.Ok := by unfold Smooth.Ok; infer_instance
/-- The envelopes for `r` of `g` summands: smoothed ones below `g`, and the raw one at `g`. -/
def stepsOf (l : List Smooth) (r : ℕ) : List ℕ := (l[r - 1]?.map (·.D)).getD env3
/-- The tails of `|ξ|` in steps of `√(g/r)/20`. -/
def tailOf (g : ℕ) (cn : List ℕ) (r : ℕ) : ℕ → ℕ := tailAt (g / (800 * r)) (cn.getD (r - 1) 0) (min (240 * r / g) 100)
/-- The check of `T₁` at the cut `k`. -/
def LevelOk (g : ℕ) (l : List Smooth) (cn : List ℕ) (k : ℕ) (t : ℚ) : Prop :=
  (∀ r ∈ Finset.Icc 1 g, (cn.getD (r - 1) 0 / 10 ^ 12 * (250662827463100050243 / 10 ^ 20) : ℚ) ^ 2 ≤ 2 * (g / (800 * r))) ∧
  ∑ r ∈ Finset.Icc 1 g, (g.choose r : ℚ) * (abel (stepsOf l r) (tailOf g cn r) r k / (10 ^ 12 * (10 ^ 7) ^ r)) ≤ t
instance (g l cn k t) : Decidable (LevelOk g l cn k t) := by unfold LevelOk; infer_instance
end AllLive.Witness
