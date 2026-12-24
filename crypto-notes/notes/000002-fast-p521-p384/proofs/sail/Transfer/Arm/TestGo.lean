import Transfer.Arm.Ends
import NistP.GoSmall.Asm.NeonCode
/-! # What the words of Go's arm64 units may need -/
namespace SailArm.Code.Go
open Isa Isa.Core Compose NistP.GoSmall.Asm

def plain : Nat := number% kept armv8 neon
def all : Nat := number% kept neon neon
def test : Test := masked [(.sve2, all - plain)]

end SailArm.Code.Go
