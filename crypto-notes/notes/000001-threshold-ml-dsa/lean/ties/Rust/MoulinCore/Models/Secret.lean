import Rust.MoulinCore.Types
/-! # Wiping and growth of secret vectors

Wiping leaves a vector empty, and making room moves no value. Allocation is taken to succeed. -/
open Aeneas Aeneas.Std Result

def moulin_core.alloc.vec.Vec.Insts.Moulin_coreSecretWipe.wipe {T : Type} (_ : zeroize.DefaultIsZeroes T)
    (_ : alloc.vec.Vec T) : Result (alloc.vec.Vec T) :=
  ok (alloc.vec.Vec.new T)

def moulin_core.secret.SecretVec.room {T : Type} (_ : zeroize.DefaultIsZeroes T) (s : alloc.vec.Vec T) (_ : Usize) :
    Result (alloc.vec.Vec T) :=
  ok s
