import NistP.GoSmall.Words.PlanesCode
import NistP.GoSmall.Words.Kernel
/-! # touch: the functions and their checks -/
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace NistP.GoSmall.Words.Planes
open Isa NistP.Word Isa.Word NistP.Edge.Sym

def touchSum (e k n id : Nat) : Sum :=
  ⟨s!"touch_{e}_{k}_{n}", [.arr 0 true false, .arr 1 true false], [⟨8, 8 * (e * n), false⟩, ⟨2, 2 * k, false⟩], false, true, id + 1, some id⟩

/-! Word functions that a run finds; they are checked below. -/
def_value touched : List (Fn × Fn) := touches.map fun (e, k, n) =>
  ((extractFault (base lit) (touchSum e k n 0)).getD default, (extract (base lit) [] (touchSum e k n 0)).getD default)
def touchOk : (Nat × Nat × Nat) × Fn × Fn → Bool
  | ((e, k, n), f, g) => noFault f (e * n) k (2 * n - 1) && check lit [some f, some g] [⟨touchSum e k n 0, []⟩]

copies touchOk

end NistP.GoSmall.Words.Planes
