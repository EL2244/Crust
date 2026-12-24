import NistP.Word.Norm
/-!
# Results that are constants in each case of some input bits

For table lookups in constant tables: for every value `v` of the bits, the results numbered in `outs` are constants
that pass the test `P v`.
-/
namespace NistP.Word
open Isa Isa.Sym

def consts : List Atom → Option (List W)
  | [] => some []
  | .c v :: r => (consts r).map (v :: ·)
  | .n _ :: _ => none

def constAt (g : Fn) (bits : List Bits) (P : Nat → List W → Bool) (v : Nat) : Bool :=
  match normAt true .nil 0 g g.nIn (fixBits bits v (idArgs g.nIn)) with
  | some h =>
    match consts h.outs with
    | some ws => P v ws
    | none => false
  | none => false

def constCases (f : Fn) (bits : List Bits) (outs : List Nat) (P : Nat → List W → Bool) : Bool :=
  match flatten .nil 0 (f.pick outs) with
  | some g => bits.all (fun s => Nat.ble s.len 64) && allBelow (constAt g bits P) (2 ^ bitsLen bits)
  | none => false

end NistP.Word
