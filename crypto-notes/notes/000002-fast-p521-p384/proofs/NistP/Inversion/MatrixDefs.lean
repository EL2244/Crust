import NistP.Inversion.Divstep

/-!
# Transition matrices of divsteps (definitions)

A divstep is linear in `(f, g)` once the case is known.  `stepMat` is twice that linear map,
`mat r s n` is `2^n` times the map of `n` steps.  This file needs no library beyond Lean's core and
everything in it is computable.
-/
namespace NistP.Inversion

/-- The integer matrix with rows `(u, v)` and `(q, r)`. -/
structure Mat where
  u : Int
  v : Int
  q : Int
  r : Int
  deriving Repr, DecidableEq

/-- The unit matrix. -/
def Mat.one : Mat := ⟨1, 0, 0, 1⟩

/-- The product `B * A` (first `A`, then `B`). -/
def Mat.mul (B A : Mat) : Mat :=
  ⟨B.u * A.u + B.v * A.q, B.u * A.v + B.v * A.r, B.q * A.u + B.r * A.q, B.q * A.v + B.r * A.r⟩

/-- The determinant. -/
def Mat.det (T : Mat) : Int := T.u * T.r - T.v * T.q

/-- The negative. -/
def Mat.neg (T : Mat) : Mat := ⟨-T.u, -T.v, -T.q, -T.r⟩

/-- Twice the linear map of the step of kind `k` taken at `s`. -/
def stepMat (k : Kind) (s : State) : Mat :=
  if s.g % 2 = 0 then ⟨2, 0, 0, 1⟩
  else if 0 ≤ s.y then ⟨0, 2, sign k.swapAdd, 1⟩
  else ⟨2, 0, sign k.keepAdd, 1⟩

/-- `2^n` times the linear map of `n` steps from `s`. -/
def mat (r : Rule) (s : State) : Nat → Mat
  | 0 => .one
  | n + 1 => (stepMat (r n) (run r s n)).mul (mat r s n)

/-- State and matrix after `n` steps in one pass (the efficient form of `run` and `mat`). -/
def runMat (r : Rule) (s : State) : Nat → State × Mat
  | 0 => (s, .one)
  | n + 1 => let p := runMat r s n; (step (r n) p.1, (stepMat (r n) p.1).mul p.2)

/-- The state with both numbers cut to their low `n` bits. -/
def State.low (n : Nat) (s : State) : State := ⟨s.y, s.f % 2 ^ n, s.g % 2 ^ n⟩

end NistP.Inversion
