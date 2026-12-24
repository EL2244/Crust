import NistP.Small.Across.Tuned.Mulx384
import NistP.Small.Prep.Mulx384
import NistP.Small.Clang.ReadFaults
import NistP.Kernel.Written
/-! # Controls: the writers on a curve with routines, under the stand-in -/
namespace NistP.Small.Across
open NistP.Edge Clang

def tuned (free : List ℕ) (a b : String) : Bool := (x86.splitOn a).length < 2 || !stillRead x86 (x86.replace a b) || Prep.Mulx384.check 65538
  ((Mulx384.Tuned.writer 65538 4 3 none (Text.Mulx384.Tuned.head 65538) (x86.replace a b)).with "fastp_code" (pieces (Text.Mulx384.dump 65538) 3 (free ++ Text.Mulx384.free) (Prep.paceOf 65538))) [] 3
def place := "%piece = getelementptr inbounds %struct.memory, ptr %m, i32 0, i32 2"

/-- the text passes with CHOICE free; refused are the stand-in that asks for CHOICE 0, the piece on the memory, and a constant changed after the first call. -/
#control chosen_pieces : [tuned [169] place place, tuned [] place place, tuned [169] place "%piece = getelementptr inbounds %struct.memory, ptr %m, i32 0, i32 0",
    tuned [169] place ("%at = getelementptr inbounds i64, ptr %m, i64 3\n  store i64 5, ptr %at, align 8\n  " ++ place)] = [true, false, false, false]

end NistP.Small.Across
