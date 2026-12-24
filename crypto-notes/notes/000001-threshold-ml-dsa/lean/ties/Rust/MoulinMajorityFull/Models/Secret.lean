import Refine.MoulinMajorityFull.Proof.StreamXof
import Rust.Std.Types
/-! # The models of secret.rs

Making room changes no value, and wiping leaves the vector empty. A secret vector is a vector in the translation. room
never fails, since allocation succeeds. -/
open Aeneas Aeneas.Std Result

namespace moulin_majority_full
/-- Rust clears the vector, fills its whole buffer with zeros and clears it again. -/
def alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe.wipe {T : Type} (_ : _root_.zeroize.DefaultIsZeroes T) (_ : alloc.vec.Vec T) :
    Result (alloc.vec.Vec T) :=
  ok (alloc.vec.Vec.new T)
/-- Rust moves the values into a larger buffer when the room left is too small, and changes none of them. -/
def secret.SecretVec.room {T : Type} (_ : _root_.zeroize.DefaultIsZeroes T) (s : alloc.vec.Vec T) (_ : Usize) :
    Result (alloc.vec.Vec T) :=
  ok s
end moulin_majority_full
