import Fips204.Statement.Algorithms
/-!
# The samplers as total functions

SampleInBall, RejNTTPoly and RejBoundedPoly give none where their bound is passed. The code's samplers return a value in every
case, with a flag that says whether the bound held. The functions here give that value in the standard's terms, for every
input, and the number of blocks that the code reads from a stream of SHAKE128. Refine.Mldsa.Proof.Exact shows that each
equals the standard's value where the standard gives one, and that the code computes it.
-/
namespace Refine.Mldsa
open Fips204

variable (p : Params) (X : Xof) (b : Bound)

/-- The lines of SampleInBall (Algorithm 29) for any tau up to 64: the polynomial c and the counter i after the bytes 8 to
b.ball - 1 of H(rho). The standard gives c where i ends at 256, and none otherwise. -/
def ballLoop (tau : ℕ) (rho : Bytes) : R × ℕ := Id.run do
  let h := bytesToBits (X.h rho 8)
  let mut c : R := .replicate _ 0
  let mut i := 256 - tau
  for j in (X.h rho b.ball).drop 8 do
    if i < 256 ∧ j.val ≤ i then
      c := c.setIfInBounds i (c.get j)
      c := c.set j (if h.getD (i + tau - 256) false then -1 else 1)
      i := i + 1
  return (c, i)

/-- The values that CoeffFromThreeBytes (Algorithm 14) accepts among the first n triples of bytes of the stream x, in
order. -/
def accepted (x : ℕ → Fin 256) (n : ℕ) : List Fq :=
  (List.range n).filterMap fun t => coeffFromThreeBytes (x (3 * t)) (x (3 * t + 1)) (x (3 * t + 2))
/-- RejNTTPoly (Algorithm 30) on the stream x, made total: the first 256 values accepted among n triples, with zeros after
them. -/
def nttPoly (x : ℕ → Fin 256) (n : ℕ) : Rq := Vector.ofFn fun j => (accepted x n).getD j 0
/-- The number of blocks of 168 bytes, 56 triples each, that the code reads from the stream x for one polynomial: the least m
from 1 to 6 such that 56 m triples hold 256 accepted values, else 6. -/
def nttBlocks (x : ℕ → Fin 256) : ℕ := ((List.range' 1 6).find? fun m => 256 ≤ (accepted x (56 * m)).length).getD 6
/-- ExpandA (Algorithm 32) made total: the entry in row r and column s is nttPoly on the stream G(rho, s, r). -/
def matrixOf (rho : Bytes) : Vector (Vector Rq p.l) p.k :=
  Vector.ofFn fun r => Vector.ofFn fun s => nttPoly (X.G (rho ++ integerToBytes s 1 ++ integerToBytes r 1)) b.ntt

/-- The half-bytes of the first b.bounded bytes of H(rho) that CoeffFromHalfByte (Algorithm 15) accepts, the low half of a
byte first. -/
def halves (rho : Bytes) : List ℕ :=
  (X.h rho b.bounded).flatMap fun z => [z.val % 16, z.val / 16].filter fun x => (coeffFromHalfByte p x).isSome
/-- RejBoundedPoly (Algorithm 31) made total: the coefficients of the first 256 accepted half-bytes, and where there are
fewer, that of the half-byte 0. -/
def boundedPoly (rho : Bytes) : R := Vector.ofFn fun j => (coeffFromHalfByte p ((halves p X b rho).getD j 0)).getD 0
/-- ExpandS (Algorithm 33) made total. -/
def vectorsOf (rho : Bytes) : Vector R p.l × Vector R p.k :=
  (Vector.ofFn fun r => boundedPoly p X b (rho ++ integerToBytes r 2),
    Vector.ofFn fun r => boundedPoly p X b (rho ++ integerToBytes (r + p.l) 2))

end Refine.Mldsa
