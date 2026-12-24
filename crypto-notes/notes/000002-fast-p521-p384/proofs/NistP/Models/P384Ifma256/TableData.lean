import NistP.Models.Common.Words
import NistP.Scalar.Comb

/-!
# P-384 with IFMA on 256 bits: the stored tables
-/
namespace NistP.Models.P384Ifma256
open Isa NistP.Word NistP.Sched

asm_words smallWords "tables.S" "small"
asm_words lowWords "tables.S" "low"
asm_words largeWords "tables.S" "large"

/-- Eight tables of six teeth, eight bits apart. -/
def smallTeeth : List Table := (List.range 8).map fun m => combTable (48 * m) 8 5

/-- A table with the teeth `1, 2, 2 ^ 4, .., 2 ^ 16`, and thirteen of seven teeth, four bits apart. -/
def largeTeeth : List Table := ⟨2 ^ 16, [1, 2, 16, 256, 4096]⟩ :: (List.range 13).map fun t => combTable (20 + 28 * t) 4 6

def smallTables : List (List (Int × Int)) := (List.range 8).map fun t => dwordTable smallWords (3072 * t) 32

/-- Where the units of 1,536 bytes begin: for each table, coordinate and half of the six words. -/
def unitStart : List Nat :=
  [0, 1536, 18816, 19008, 3072, 4608, 19200, 19392, 6144, 7680, 19584, 19776, 18432, 9216, 19968, 20160, 10752, 12288,
   20352, 20544, 18624, 13824, 20736, 20928, 15360, 16896, 21120, 21312, 21504, 21696, 23808, 24000, 21888, 22080,
   24192, 24384, 22272, 22464, 24576, 24768, 22656, 22848, 24960, 25152, 23040, 23232, 25344, 25536, 23424, 23616,
   25728, 25920]

/-- The first twelve units lie in one piece, the others in turns of 192 bytes. -/
def place (u d : Nat) : Nat :=
  let s := unitStart.getD u 0
  if s < 18432 then s + d else s + d / 192 * 7680 + d % 192

def largeTables : List (List (Int × Int)) :=
  let low := blocks lowWords 0 6
  let bl := blocks largeWords 0 156
  (entriesOf 32 fun e c => sumTo (fun w => 2 ^ (64 * w) * readAt low (8 * (32 * (6 * c + w) + e)) 8) 6) ::
    (List.range 13).map fun t => entriesOf 64 fun e c =>
      sumTo (fun w => 2 ^ (64 * w) * readAt bl (place (4 * t + 2 * c + w / 3) (512 * (w % 3) + 8 * e)) 8) 6

theorem smallTables_check : areCombs params384 {} (params384.gx, params384.gy) smallTeeth smallTables = true := by
  decide +kernel

theorem largeTables_check : areCombs params384 {} (params384.gx, params384.gy) largeTeeth largeTables = true := by
  decide +kernel

/-- STATUS: P-384, IFMA on 256 bits: the stored table of 24,576 bytes holds the multiples of `G` that the teeth
of the comb name. -/
theorem smallTables_hold : Holds smallTeeth P384.G {} smallTables := holds_of_areCombs P384.G_isAff smallTables_check

/-- STATUS: The same for the table of 82,944 bytes. -/
theorem largeTables_hold : Holds largeTeeth P384.G {} largeTables := holds_of_areCombs P384.G_isAff largeTables_check

end NistP.Models.P384Ifma256
