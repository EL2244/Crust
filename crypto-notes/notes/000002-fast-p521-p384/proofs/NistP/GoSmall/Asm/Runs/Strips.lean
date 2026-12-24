import NistP.GoSmall.Asm.Eval
import NistP.GoSmall.Asm.PlanesCode
import NistP.GoSmall.Check.FindStrips
/-! # The units of planes on runs, as they are found -/
namespace NistP.GoSmall.Asm.Runs
open Isa

def product (name : String) (planes width : Nat) (lane : Fn) : Strip := Strip.find ifma name planes width 0 0 false true true 2 (11 * 1032, 200) lane
def sum (name : String) (planes flag : Nat) (lane : Fn) : Strip := Strip.find ifma name planes 4 1 flag false false false 2 (11 * 1032, 0) lane
def move (name : String) (planes step : Nat) : Strip := Strip.find ifma name planes 4 2 step (step == 0) false false 2 (11 * 1032, 0) (Strip.latter planes)

end NistP.GoSmall.Asm.Runs
