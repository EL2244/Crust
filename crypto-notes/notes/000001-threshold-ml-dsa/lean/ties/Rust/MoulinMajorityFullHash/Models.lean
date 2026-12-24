import Rust.MoulinMajorityFull.Models.Types
import Rust.Std.Types
/-! # The models under the translation of the hashes

aligned reads the address of a buffer, which no translated value holds. The model gives a place below 4 from the
tables, the same at each call, where Rust may give each buffer its own; the claim holds for each table. The place only
sets where the four states lie in the buffer, so it changes no value that the code reads. A wiped vector is empty. -/
open Aeneas Aeneas.Std Result
def moulin_majority_full_hash.hash.aligned [X : MoulinMajority.Rust.Ext] (_ : Slice U64) : Result Usize :=
  ok (.ofNatCore (X.align % 4) (by have := Nat.mod_lt X.align (show 0 < 4 by decide); scalar_tac))
def moulin_majority_full_hash.alloc.vec.Vec.Insts.Moulin_majority_fullSecretWipe.wipe {T : Type} (_ : zeroize.DefaultIsZeroes T) (_ : alloc.vec.Vec T) :
    Result (alloc.vec.Vec T) := ok (alloc.vec.Vec.new T)
