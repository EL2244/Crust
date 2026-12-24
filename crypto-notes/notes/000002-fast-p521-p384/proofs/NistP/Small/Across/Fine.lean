import NistP.Small.Across.Stand
/-! # What the proofs on the stand-in ask of the runs and of the text -/
namespace NistP.Small.Across
open NistP.Edge

/-- No number twice, and none of the bits of seen -/
def distinct : List Nat → Nat → Bool
  | [], _ => true
  | a :: l, seen => !seen.testBit a && distinct l (seen ||| 1 <<< a)

/-- Cells lie in the memory, results go to different cells, and sizes are modest. -/
def fine (runs : List (Nat × Run)) : Bool := !runs.isEmpty && runs.all fun (_, r) =>
  r.memIn.all (· < memoryWords) && r.memOut.all (· < memoryWords) && r.consts.all (·.1 < memoryWords) && distinct r.memOut 0 &&
  [r.prog.length, r.tables, r.in0, r.in1, r.out].all (· ≤ 2 ^ 20) && !r.prog.isEmpty

/-- P defines none of the names that stand outside. -/
def unnamed (P : Program) (symbol : String) (runs : List (Nat × Run)) : Bool :=
  (symbol :: "fastp_control" :: runs.flatMap fun x => [s!"fastp_machine{x.1}", s!"fastp_left{x.1}"]).all (fun f => (P.funcs.lookup f).isNone) &&
  ("fastp_control" :: runs.flatMap fun x => [s!"fastp_machine{x.1}", s!"fastp_left{x.1}"]).all (· != symbol)

end NistP.Small.Across
