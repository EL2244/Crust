import Rust.MoulinCoreHash.Types
/-! # What the translation of the hash functions leaves out

aligned reads the address of a buffer, which no value of the translation holds. The model gives a place below 4, and the
claims hold for each place. A wiped vector is empty. -/
open Aeneas Aeneas.Std Result

class moulin_core_hash.Ext where
  place : ℕ

def moulin_core_hash.hash.aligned [X : moulin_core_hash.Ext] (_ : Slice U64) : Result Usize :=
  ok (.ofNatCore (X.place % 4) (by have := Nat.mod_lt X.place (show 0 < 4 by decide); scalar_tac))

def moulin_core_hash.alloc.vec.Vec.Insts.Moulin_coreSecretWipe.wipe {T : Type} (_ : zeroize.DefaultIsZeroes T)
    (_ : alloc.vec.Vec T) : Result (alloc.vec.Vec T) :=
  ok (alloc.vec.Vec.new T)
