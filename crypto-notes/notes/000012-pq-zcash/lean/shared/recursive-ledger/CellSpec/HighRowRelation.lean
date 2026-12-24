import CellSpec.CellRelation
namespace Cell
open Bits
/-- with control bits 56 and 63 set, words 180-183 hold the second 32 B of the compression output -/
def HiRel (z : Nat → BitVec 64) : Prop := (z 167).getLsbD 56 = true → (z 167).getLsbD 63 = true →
  halves z 360 8 = (List.range 8).map fun i => BlakeCompression.rd (BlakeCompression.rounds 7 (halves z 352 8 ++ BlakeCompression.IV.take 4 ++ [(z 166).extractLsb' 0 32, (z 166).extractLsb' 32 32, half z 334 &&& 0xff#32, half z 335 &&& 0xff#32]) (halves z 336 16)) (i + 8) ^^^ BlakeCompression.rd (halves z 352 8) i
end Cell
