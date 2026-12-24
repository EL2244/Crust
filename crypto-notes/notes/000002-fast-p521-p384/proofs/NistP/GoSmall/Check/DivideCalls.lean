import NistP.GoSmall.Check.Calls
/-! # Contracts of the units of the inversion with IFMA (part of the statements) -/
namespace NistP.GoSmall.Asm
open Isa Isa.Core Isa.X86

/-- A function on a division (division.go: x, m, matrix, inv, 105 words, which are the first inputs) with further arguments, and k words of stack below the
return address.  MXCSR is mx, and its flags end set.  Results: the first `x`, and the matrix if `matrix`.  With `shown`, the 105 words are public. -/
def divisionCall (nD entry k mx : Nat) (args : List Nat) (matrix shown : Bool) (zeros : List Nat) : Contract :=
  let cells := (List.range 105).map (Place.cell (nD + 1))
  { entry
    regions := [⟨nD, 0, 8 * k, true⟩, ⟨nD, 8 * k, 8 * (k + 2 + args.length), false⟩, ⟨nD + 1, 0, 384, true⟩, ⟨nD + 1, 384, 768, false⟩,
      ⟨nD + 1, 768, 832, matrix⟩, ⟨nD + 1, 832, 840, false⟩]
    aligns := []
    pre := [(.reg 4, .ptr nD (.ofNat 64 (8 * k))), (.reg Loc.mxcsr, .c (.ofNat 64 mx)), (.cell nD (k + 1), .ptr (nD + 1) 0)] ++
      args.zipIdx.map (fun e => (.cell nD (k + 2 + e.2), .c (.ofNat 64 e.1))) ++ (cells ++ [Place.reg 5, .cell nD k]).zipIdx.map fun e => (e.1, .inp e.2)
    post := (cells.take 48 ++ if matrix then (cells.drop 96).take 8 else []).zipIdx.map (fun e => (e.1, .out e.2)) ++
      [(.reg 4, .ptr nD (.ofNat 64 (8 * k + 8))), (.reg 5, .inp 105), (.reg Loc.mxcsr, .c 0x1fbf)] ++
      (List.range k).map (fun i => (.cell nD i, if i ∈ zeros then .c 0 else .any)) ++
      regs uppers ++ ((List.range Loc.count).filter (![4, 5, Loc.mxcsr].contains ·)).map fun l => (.reg l, .any)
    exit := .inp 106
    pub := if shown then List.range 106 else [105] }

/-- update(s, least), and divide(s, passes, public), whose word for the counter ends cleared. -/
def updateCall (nD entry mx least : Nat) : Contract := divisionCall nD entry 3 mx [least] false false []
def divideCall (nD entry mx passes : Nat) (shown : Bool) : Contract := divisionCall nD entry 4 mx [passes, shown.toNat] true shown [2]

end NistP.GoSmall.Asm
