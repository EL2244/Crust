import NistP.GoSmall.Asm.EvalAvx2
import NistP.GoSmall.Check.Woven
/-! # The functions of the lanes of scanPairs -/
namespace NistP.GoSmall.Asm.Runs
open Isa
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def_value woven8x0 : List Fn := wovenLanes avx2 "Lgo_scanpairs384" 8 8 0
def_value woven8x1 : List Fn := wovenLanes avx2 "Lgo_scanpairs384" 8 8 1
def_value woven16x0 : List Fn := wovenLanes avx2 "Lgo_scanpairs384" 8 16 0
def_value woven16x1 : List Fn := wovenLanes avx2 "Lgo_scanpairs384" 8 16 1

end NistP.GoSmall.Asm.Runs
