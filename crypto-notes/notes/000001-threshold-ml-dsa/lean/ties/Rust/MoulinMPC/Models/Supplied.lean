import Rust.MoulinMPC.Types
/-! # Calls through the pointer to a supplied map

A call runs the method of the value's own type. -/
open Aeneas Aeneas.Std Result

def moulin_mpc.program.outside.supplied.Supplied.new {L : Type} (I : moulin_mpc.program.outside.Linear L) (map : alloc.sync.Arc L) :
    Result moulin_mpc.program.outside.supplied.Supplied :=
  ok ⟨I.apply map.val, I.transpose map.val⟩

def moulin_mpc.program.outside.supplied.Supplied.apply (s : moulin_mpc.program.outside.supplied.Supplied) (inputs : Slice moulin_core.field.Fp) :
    Result (moulin_core.secret.Secret (alloc.vec.Vec moulin_core.field.Fp)) :=
  s.onShares inputs

def moulin_mpc.program.outside.supplied.Supplied.transpose (s : moulin_mpc.program.outside.supplied.Supplied) (outputs : Slice moulin_core.field.Fp) :
    Result (alloc.vec.Vec moulin_core.field.Fp) :=
  s.onWeights outputs
