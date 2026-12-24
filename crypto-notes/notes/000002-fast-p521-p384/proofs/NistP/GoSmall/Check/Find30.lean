import NistP.GoSmall.Check.Find
import NistP.GoSmall.Check.Divide30
/-! # Searches for the checks of the inversion for AVX2.  No proof looks into them. -/
namespace NistP.GoSmall.Asm.Divide30
open Isa Isa.Core Isa.X86 Isa.Sym
open Divide (label)

def passFind (p : Program) : Contract × Nat :=
  let k := stepsTo p (passJob p 0) (.code (label p "divide30_1" + (p.code.drop (label p "divide30_1")).findIdx (·.mn == .s .test)))
  (((check p (passJob p k)).getD default).1, k)
def restFind (p : Program) (c : Contract) (N : Nat) (shown : Bool) : List Nat :=
  if shown then loop.find p (divideRest p N true) [⟨17, c, 172, 93⟩] N true else [stepsOf p (divideRest p N false) [⟨17, c, 172, 93⟩]]
def divideHeads (p : Program) (N : Nat) (shown : Bool) := headFind p (divide30Call p.data.length (label p "divide30") · N shown) (divideRest p N shown) 169 88
def updateHeads (p : Program) (least : Nat) := headFind p (update30Call p.data.length (label p "update30") · least) (updateRest p least) 169 80

end NistP.GoSmall.Asm.Divide30
