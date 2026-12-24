import NistP.Small.Across.Clang.Mulx384
import NistP.Small.Across.Clang.Ifma384
import NistP.Small.Across.Clang.Neon384
import NistP.Small.Init.Mulx384Laws
import NistP.Small.Prep.Neon384
import NistP.Small.Prep.Mulx384
import NistP.Small.Prep.Ifma384
import NistP.Small.Clang.ReadFaults
import NistP.Kernel.Written
/-! # Controls: faults in the writers, under the stand-in -/
namespace NistP.Small.Across
open NistP.Edge Clang

def mulx (a b : String) : Bool := (x86.splitOn a).length < 2 || !stillRead x86 (x86.replace a b) || Prep.Mulx384.check 2
  ((Mulx384.writer 2 3 3 none (Text.Mulx384.head 2) (x86.replace a b)).with "fastp_code" (pieces (Text.Mulx384.dump 2) 3 Text.Mulx384.free (Prep.paceOf 2))) [] 3
def ifma (pace : ℕ) : Bool := Prep.Ifma384.check 3 ((Ifma384.writer 3 3 0 none).with "fastp_code" (pieces (Text.Ifma384.dump 3) 0 Text.Ifma384.free pace)) [] 0
def first := "%piece = getelementptr inbounds %struct.memory, ptr %m, i32 0, i32 2"

#control taken : (mulx first first && ifma (Prep.paceOf 3)) = true
/-- refused are the piece on the memory, a piece without END, another program, a turned status, a constant or PACE changed after the first call, and another PACE over IFMA. -/
#control refused_pieces : [mulx first "%piece = getelementptr inbounds %struct.memory, ptr %m, i32 0, i32 0",
    mulx "store i64 0, ptr %arrayidx, align 8, !tbaa !5\n  call void @fastp_clear_x18" "store i64 1, ptr %arrayidx, align 8, !tbaa !5\n  call void @fastp_clear_x18",
    mulx "@run(ptr noundef %c, i32 noundef 13," "@run(ptr noundef %c, i32 noundef 12,", mulx "%lnot = xor i1 %tobool26, true" "%lnot = xor i1 %tobool26, false",
    mulx first ("%at = getelementptr inbounds i64, ptr %m, i64 3\n  store i64 5, ptr %at, align 8\n  " ++ first),
    mulx first ("%at = getelementptr inbounds i64, ptr %m, i64 119\n  store i64 16, ptr %at, align 8\n  " ++ first), ifma (Prep.paceOf 3 + 2)].any id = false

def neon (a b : String) : Bool := (a64.splitOn a).length < 2 || !stillRead a64 (a64.replace a b) || Prep.Neon384.check 4
  ((Neon384.writer 4 3 3 none (Text.Neon384.head 4) (a64.replace a b)).with "fastp_code" (pieces (Text.Neon384.dump 4) 3 Text.Neon384.free (Prep.paceOf 4))) [] 3
def init (a b : String) : Bool := (x86.splitOn a).length < 2 || !stillRead x86 (x86.replace a b) || Small.Init.Mulx384.check 2
  ((Mulx384.maker 2 1 (x86.replace a b)).with "fastp_code" (pieces (Small.Init.both (Text.Mulx384.dump 2)) 0 Text.Mulx384.free (Prep.paceOf 2))) [] (Text.Mulx384.head 2) (Small.Init.Mulx384.known 2)
def line := "%and = and i64 %div, 7"
#control taken_more : (neon first first && init line line) = true
/-- refused are a memory off its cache line, on both machines and in fastp_init, and another generator. -/
#control refused_places : [mulx line "%and = and i64 %div, 3", neon line "%and = and i64 %div, 3", init line "%and = and i64 %div, 3", init "3617de4a" "3617de4b"].any id = false

open Text C384 Text.Mulx384 in
def counting (step : String) : Bool :=
  let P := Clang.program x86 "mulx384" (heads ++ C.system) fun o => preparer (dump 2) (Text.Mulx384.head 2) ((Text.Mulx384.head 2).getD stampAt 0) 3 3 none o ++
    (counter "fastp_run_mulx384").replace "k + 1" step
  (P.funcs.lookup (Prep.entry (dump 2) 3).name).isNone || Prep.Mulx384.check 2 (P.with "fastp_code" (pieces (dump 2) 3 Text.Mulx384.free (Prep.paceOf 2))) [] 3
/-- refused are a piece skipped and calls that are not counted. -/
#control refused_counts : ["k + 1", "k + 2", "k"].map counting = [true, false, false]

end NistP.Small.Across
