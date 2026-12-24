/-! A mechanical check, laneOk, of the part of the link circuit's description that specifies its lane. That part is the sequence of words s 0, s 1, ...: header, class id, weights, kinds, blocks and matrix. -/
namespace EitherOrderSigning
def sgn (u : Nat) : Int := if u < 2 ^ 63 then u else u - 2 ^ 64
def wIn (p : Nat) : Int := if p < 12 then 2 ^ p else -4096
def wOut (p : Nat) : Int := if p < 10 then 8192 * 2 ^ p else if p < 22 then -2048 * 2 ^ (p - 10) else if p < 34 then 2 ^ (p - 22) else if p = 34 then 1024 else -5120
/-- 2 public, 1 hashed (+ 16 on its first plane), 0 free -/
def kind (p : Nat) : Nat := if p < 10 then 2 else if p = 10 then 17 else if p < 22 then 1 else 0
def laneOk (s : Nat → Nat) (T : Nat) (xb : List (List Nat)) : Bool :=
  ((List.range 13).all fun p => sgn (s (13 + p)) == wIn p) && ((List.range 36).all fun p => sgn (s (26 + 2 * p)) == wOut p && s (27 + 2 * p) == kind p) &&
  ((List.range 9).map s == [0x656e616c, T.log2, 8380417, 1753, 8, 65543, 13, 36, 0] && 2 ^ T.log2 == T && xb == (List.range T).map fun n => (List.range 48).map fun j => s (98 + 48 * n + j))
end EitherOrderSigning
