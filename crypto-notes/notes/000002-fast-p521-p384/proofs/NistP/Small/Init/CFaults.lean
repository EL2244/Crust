import NistP.Small.Clang.ReadFaults
import NistP.Small.Init.Mulx384Laws
import NistP.Small.Init.Ifma384Laws
import NistP.Small.Text.Mulx384Plain
/-! # Controls: faults in fastp_init -/
namespace NistP.Small.Init
open NistP.Small.Text Text.Mulx384
set_option maxRecDepth 20000

def edit (s a b : String) : String := if (s.splitOn a).length > 1 then s.replace a b else s ++ "\n"
def clang (a b : String) : Bool := !Clang.stillRead Clang.x86 (edit Clang.x86 a b) || Mulx384.check 2 (Mulx384.maker 2 1 (edit Clang.x86 a b)) [] (Text.Mulx384.head 2) (Mulx384.known 2)

/-- another generator, another order, a word behind the programs, the second comb off its cache line, and COLD in later runs over IFMA are refused. -/
#control init_refused : [clang "3617de4a" "3617de4b", clang "ecec196accc52973" "ecec196accc52971", Mulx384.check 2 (Mulx384.maker 2 1) [] (Text.Mulx384.head 2) (Mulx384.known 2 + 1),
    clang ", -8\n" ", -4\n",
    let t := edit Clang.x86 "%and = and i64 %1, -5" "%and = and i64 %1, -1"; !Clang.stillRead Clang.x86 t || Ifma384.check 3 (Ifma384.maker 3 1 t) [] (Text.Ifma384.head 3) (Ifma384.known 3)].any id = false

/-- a program whose length was never set is refused. -/
#control unset_refused : [clang "store i32 0, ptr %length, align 8, !tbaa !13\n  %top = getelementptr inbounds %struct.program, ptr %p, i32 0, i32 4" "%top = getelementptr inbounds %struct.program, ptr %p, i32 0, i32 4",
    clang "%lengthless" ""] = [false, true]

/-- a curve that was not cleared, and one that was made, are refused as failures. -/
#control unmade_taken : [edit (unmade 256 0) "fastp_init(&c, &w, 256, 0)" "1", unmade 384 0].any (fun d => let P := Text.Mulx384.plain d; (P.funcs.lookup unmadeSum.name).isNone || failsOk P unmadeSum refusals) = false

end NistP.Small.Init
