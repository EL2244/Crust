import NistP.Small.Clang.Faults
import NistP.Small.Init.CFaults
/-! # Controls: the calls of the machine while tables are written -/
namespace NistP.Small.Clang

def flush := "  %call2 = call i32 %3(ptr noundef %4, ptr noundef %5, ptr noundef null, ptr noundef null, ptr noundef null, ptr noundef null)\n"
def faults : List (String × String) := [(flush, ""), (flush, flush.replace "ptr noundef %4, ptr noundef %5" "ptr noundef %5, ptr noundef %4"),
  ("%and = and i64 %div, 7", "%and = and i64 %div, 6"), ("i64 1360, i1 false)", "i64 8, i1 false)")]

#control counted : (seeded 0 flush flush && seeded 3 flush flush && Init.clang flush (flush ++ "\n")) = true
/-- a piece run twice; a call through a pointer is stuck on other targets, so the copy adds to what is stuck. -/
#control twice : (let t := x86.replace flush (flush ++ flush.replace "%call2" "%again")
    t == x86 || !stillRead t x86 || [0, 3].any (fun i => Prep.Mulx384.check 2 (Mulx384.writer 2 3 i none (Text.Mulx384.head 2) t) [] i) ||
      Init.Mulx384.check 2 (Init.Mulx384.maker 2 1 t) [] (Text.Mulx384.head 2) (Init.Mulx384.known 2)) = false
/-- a piece not run at all, program and memory exchanged, the memory off its line, the constants not copied. -/
#control miscounted : faults.any (fun e => seeded 0 e.1 e.2 || seeded 3 e.1 e.2 || (x86.splitOn e.1).length < 2 || Init.clang e.1 e.2) = false

end NistP.Small.Clang
