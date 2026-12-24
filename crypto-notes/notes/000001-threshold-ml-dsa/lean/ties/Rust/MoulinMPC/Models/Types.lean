import Rust.MoulinCore.Types
/-! # A map that a design supplies

The code holds it behind a pointer to a trait object, which is read as the two functions that the program calls. -/
open Aeneas Aeneas.Std

structure moulin_mpc.program.outside.supplied.Supplied where
  onShares : Slice moulin_core.field.Fp → Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp))
  onWeights : Slice moulin_core.field.Fp → Result (alloc.vec.Vec moulin_core.field.Fp)
