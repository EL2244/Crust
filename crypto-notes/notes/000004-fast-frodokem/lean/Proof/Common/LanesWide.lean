import Proof.Common.Subword

/-!
# Lanes of a function of two words

Lane `j` of `both2 f`, `both4 f`, `both8 f` and `both16 f` of two words is `f` of lane `j` of
each, at any width of lane and in words of any width that has the lanes.
-/

namespace FrodoAsm

theorem bits_at_both2 {w N : Nat} (f : BitVec w → BitVec w → BitVec w) (X Y : BitVec N)
    (hN : 2 * w ≤ N) (j : Nat) (hj : j < 2) :
    (bits_at (both2 f X Y) (w * j) w : BitVec w) =
      f (bits_at X (w * j) w) (bits_at Y (w * j) w) :=
  bits_at_of_lanes 2 _ hN j hj

theorem bits_at_both4 {w N : Nat} (f : BitVec w → BitVec w → BitVec w) (X Y : BitVec N)
    (hN : 4 * w ≤ N) (j : Nat) (hj : j < 4) :
    (bits_at (both4 f X Y) (w * j) w : BitVec w) =
      f (bits_at X (w * j) w) (bits_at Y (w * j) w) :=
  bits_at_of_lanes 4 _ hN j hj

theorem bits_at_both8 {w N : Nat} (f : BitVec w → BitVec w → BitVec w) (X Y : BitVec N)
    (hN : 8 * w ≤ N) (j : Nat) (hj : j < 8) :
    (bits_at (both8 f X Y) (w * j) w : BitVec w) =
      f (bits_at X (w * j) w) (bits_at Y (w * j) w) :=
  bits_at_of_lanes 8 _ hN j hj

theorem bits_at_both16 {w N : Nat} (f : BitVec w → BitVec w → BitVec w) (X Y : BitVec N)
    (hN : 16 * w ≤ N) (j : Nat) (hj : j < 16) :
    (bits_at (both16 f X Y) (w * j) w : BitVec w) =
      f (bits_at X (w * j) w) (bits_at Y (w * j) w) :=
  bits_at_of_lanes 16 _ hN j hj

end FrodoAsm
