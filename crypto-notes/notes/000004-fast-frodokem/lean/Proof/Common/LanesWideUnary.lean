import Proof.Common.Subword

/-!
# Lanes of a function of one word

Lane `j` of `each2 f`, `each4 f`, `each8 f` and `each16 f` of a word is `f` of lane `j` of the
word, in a result of any width that has the lanes.
-/

namespace FrodoAsm

theorem bits_at_each2 {w v N M : Nat} (f : BitVec w → BitVec v) (X : BitVec N)
    (hM : 2 * v ≤ M) (j : Nat) (hj : j < 2) :
    (bits_at (each2 f X : BitVec M) (v * j) v : BitVec v) =
      f (bits_at X (w * j) w) :=
  bits_at_of_lanes 2 _ hM j hj

theorem bits_at_each4 {w v N M : Nat} (f : BitVec w → BitVec v) (X : BitVec N)
    (hM : 4 * v ≤ M) (j : Nat) (hj : j < 4) :
    (bits_at (each4 f X : BitVec M) (v * j) v : BitVec v) =
      f (bits_at X (w * j) w) :=
  bits_at_of_lanes 4 _ hM j hj

theorem bits_at_each8 {w v N M : Nat} (f : BitVec w → BitVec v) (X : BitVec N)
    (hM : 8 * v ≤ M) (j : Nat) (hj : j < 8) :
    (bits_at (each8 f X : BitVec M) (v * j) v : BitVec v) =
      f (bits_at X (w * j) w) :=
  bits_at_of_lanes 8 _ hM j hj

theorem bits_at_each16 {w v N M : Nat} (f : BitVec w → BitVec v) (X : BitVec N)
    (hM : 16 * v ≤ M) (j : Nat) (hj : j < 16) :
    (bits_at (each16 f X : BitVec M) (v * j) v : BitVec v) =
      f (bits_at X (w * j) w) :=
  bits_at_of_lanes 16 _ hM j hj

end FrodoAsm
