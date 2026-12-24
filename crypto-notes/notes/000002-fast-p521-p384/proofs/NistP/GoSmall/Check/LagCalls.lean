import NistP.GoSmall.Check.Calls
/-! # The contract of divideNEON (part of the statements) -/
namespace NistP.GoSmall.Asm
open Isa Isa.Core Isa.X86

/-- divideNEON(l, modulus, inverse, count, public).  Inputs: the 38 words of l, the 76 bytes of modulus in ten words, inverse, and the return address;
results: the words of l.  With `shown`, all inputs are public. -/
def lagCall (nD entry count : Nat) (shown : Bool) : Contract :=
  let c := leaf true nD entry [.buf [(0, 38)] true, .buf [(0, 10)] false, .unused, .word count, .word shown.toNat]
  { c with regions := [⟨nD, 8, 41, false⟩, ⟨nD + 1, 0, 304, true⟩, ⟨nD + 2, 0, 76, false⟩]
           pre := c.pre.dropLast ++ [(.cell nD 3, .inp 48), (.reg (A64.xLoc 30), .inp 49)]
           post := c.post.map fun e => if e.2 == .inp 48 then (e.1, .inp 49) else e
           exit := .inp 49
           pub := if shown then List.range 49 else [] }

end NistP.GoSmall.Asm
