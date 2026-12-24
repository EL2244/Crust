import NistP.GoSmall.Check.Lag
import NistP.GoSmall.Check.Find
/-! # Searches for the checks of divideNEON.  No proof looks into them. -/
namespace NistP.GoSmall.Asm.Lag
open Isa Isa.Core Isa.X86 Isa.Sym

/-- A group ends five instructions before the return. -/
def passSteps (p : Program) : Nat := stepsTo p (passJob p 0) (.code (Divide.label p "divideneon_2" - 5))
def passFound (p : Program) : Contract := ((check p (passJob p (passSteps p))).getD default).1
def secretSteps (p : Program) (N : Nat) : Nat := stepsOf p (lagCall p.data.length (Divide.label p "divideneon") N false) [⟨13, passFound p, 54, 44⟩]
def shownSteps (p : Program) (N : Nat) : List Nat := let c := passFound p
  (loop.paths N).map fun x => stepsTo p { jobOf (lagCall p.data.length (Divide.label p "divideneon") N true) 0 [⟨13, c, 54, 44⟩] with path := jumps false x } (.inp 49)

end NistP.GoSmall.Asm.Lag
