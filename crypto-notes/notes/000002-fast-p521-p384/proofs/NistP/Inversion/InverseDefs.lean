import NistP.Inversion.MatrixDefs

/-!
# Modular inversion by blocks of divsteps (definitions)

Beside `f` and `g` run two cofactors `d` and `e` with `d x = c f` and `e x = c g` modulo `M`, for a
public constant `c`.  A block computes the matrix of `N` steps from the low `N` bits of `f` and `g`
and applies it to the four long numbers.  For `f, g` the division by `2^N` is exact; for `d, e` a
multiple of `M` is added first that makes a division by `2^k` exact (Montgomery's trick).

This file needs no library beyond Lean's core and everything in it is computable.
-/
namespace NistP.Inversion

/-- `(a + t M) / 2^k` with `t = a w mod 2^k`; the division is exact if `w = -1/M` modulo `2^k`. -/
def montDiv (M w : Int) (k : Nat) (a : Int) : Int := (a + a * w % 2 ^ k * M) / 2 ^ k

/-- Counter and long numbers. -/
structure Long where
  y : Int
  f : Int
  g : Int
  d : Int
  e : Int
  deriving Repr, DecidableEq

/-- The divstep state inside. -/
def Long.state (s : Long) : State := ⟨s.y, s.f, s.g⟩

/-- One block: `N` steps of the rule on the low bits, then the update of the long numbers. -/
def block (r : Rule) (M w : Int) (N k : Nat) (s : Long) : Long :=
  let p := runMat r (s.state.low N) N
  let T := p.2
  ⟨p.1.y, (T.u * s.f + T.v * s.g) / 2 ^ N, (T.q * s.f + T.r * s.g) / 2 ^ N,
    montDiv M w k (T.u * s.d + T.v * s.e), montDiv M w k (T.q * s.d + T.r * s.e)⟩

/-- `b` blocks. -/
def blocks (r : Rule) (M w : Int) (N k : Nat) (s : Long) : Nat → Long
  | 0 => s
  | b + 1 => block (r.drop (N * b)) M w N k (blocks r M w N k s b)

/-- The inverse of `x` modulo `M` by `b` blocks of `N` steps, dividing the cofactors by `2^(N+j)` in
each block.  The surplus `2^(j b)` is put into `e` at the start. -/
def inverse (r : Rule) (M w : Int) (N j b : Nat) (x : Int) : Int :=
  let s := blocks r M w N (N + j) ⟨0, M, x, 0, 2 ^ (j * b) % M⟩ b
  (if s.f < 0 then -s.d else s.d) % M

/-- The update that keeps `d, e` in `(-2M, M)` (libsecp256k1): `M` is added to a negative input, and
a multiple of `M` is subtracted that makes the division exact; `w = 1/M` modulo `2^N`. -/
def signedUpdate (M w : Int) (N : Nat) (u v d e : Int) : Int :=
  let m := (if d < 0 then u else 0) + (if e < 0 then v else 0)
  let a := u * d + v * e
  (a + (m - (w * a + m) % 2 ^ N) * M) / 2 ^ N

/-- The end of that form: from `(-2M, M)` to `[0, M)` with the sign of `f`. -/
def signedFinish (M f d : Int) : Int :=
  let d := if d < 0 then d + M else d
  let d := if f < 0 then -d else d
  if d < 0 then d + M else d

/-- The end for `M = 2^n - δ`: add `c M`, fold the bits from `n` on, subtract `M` once if needed. -/
def foldFinish (n : Nat) (δ c d : Int) : Int :=
  let a := d + c * (2 ^ n - δ)
  let b := a % 2 ^ n + a / 2 ^ n * δ
  if b < 2 ^ n - δ then b else b - (2 ^ n - δ)

end NistP.Inversion
