import NistP.Small.Check.Clang
import NistP.Small.Clang.Lowered
import NistP.Kernel.Written
/-! # For controls: a changed text of IR is still read -/
namespace NistP.Small.Clang
open NistP.Edge

def stops (f : Func) : ℕ := ((toString (repr f.body)).splitOn "Code.stop").length
/-- t is read, with the functions of t₀, and holds no more that is not read. -/
def stillRead (t₀ t : String) : Bool :=
  let read (x : String) := (Llvm.read x 0 (fun _ _ => none) true 256).1.funcs
  let (a, b) := (read t₀, read t)
  0 < a.length && a.map (·.1) == b.map (·.1) && (a.zip b).all fun (x, y) => x.2 == y.2 || stops y.2 ≤ stops x.2

/-- An instruction that is not read, and a text that is refused, are seen. -/
#control unread : (stillRead x86 x86 && !stillRead x86 (x86.replace "%and = and i64 %div, 7" "%and = frem i64 %div, 7") && !stillRead x86 (x86.replace "define internal ptr @memory_of(" "define internal ptr @memory_of((")) = true

end NistP.Small.Clang
