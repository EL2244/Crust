import NistP.GoSmall.Check.Calls
/-! # Contracts of the units of the inversion for AVX2 (part of the statements) -/
namespace NistP.GoSmall.Asm
open Isa Isa.Core Isa.X86

/-- A function on a division30 (division30.go: below, x, m, matrix, inv, 168 words, which are the first inputs) with further arguments, and k words of stack
below the return address.  MXCSR is mx, and its flags end set.  Results: below and x, and the matrix if `matrix`.  With `shown`, all inputs are public. -/
def division30Call (nD entry k mx : Nat) (args : List Nat) (matrix shown : Bool) (zeros : List Nat) : Contract :=
  let cells := (List.range 168).map (Place.cell (nD + 1))
  { entry
    regions := [⟨nD, 0, 8 * k, true⟩, ⟨nD, 8 * k, 8 * (k + 2 + args.length), false⟩, ⟨nD + 1, 0, 640, true⟩, ⟨nD + 1, 640, 1248, false⟩,
      ⟨nD + 1, 1248, 1312, matrix⟩, ⟨nD + 1, 1312, 1344, false⟩]
    aligns := []
    pre := [(.reg 4, .ptr nD (.ofNat 64 (8 * k))), (.reg Loc.mxcsr, .c (.ofNat 64 mx)), (.cell nD (k + 1), .ptr (nD + 1) 0)] ++
      args.zipIdx.map (fun e => (.cell nD (k + 2 + e.2), .c (.ofNat 64 e.1))) ++ (cells ++ [Place.reg 5, .cell nD k]).zipIdx.map fun e => (e.1, .inp e.2)
    post := (cells.take 80 ++ if matrix then (cells.drop 156).take 8 else []).zipIdx.map (fun e => (e.1, .out e.2)) ++
      [(.reg 4, .ptr nD (.ofNat 64 (8 * k + 8))), (.reg 5, .inp 168), (.reg Loc.mxcsr, .c 0x1fbf)] ++
      (List.range k).map (fun i => (.cell nD i, if i ∈ zeros then .c 0 else .any)) ++
      regs uppers ++ ((List.range Loc.count).filter (![4, 5, Loc.mxcsr].contains ·)).map fun l => (.reg l, .any)
    exit := .inp 169
    pub := if shown then List.range 169 else [168] }

/-- update30(s, least), and divide30(s, passes, public), whose word for the counter ends cleared. -/
def update30Call (nD entry mx least : Nat) : Contract := division30Call nD entry 3 mx [least] false false []
def divide30Call (nD entry mx passes : Nat) (shown : Bool) : Contract := division30Call nD entry 4 mx [passes, shown.toNat] true shown [2]

end NistP.GoSmall.Asm
