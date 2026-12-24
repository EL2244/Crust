import NistP.Small.Extra.A64.Found384
import NistP.Small.Extra.A64.Wide384
import NistP.Kernel.Written
import Isa.Text
/-! # Controls: faults in the programs of fastp_extend and in the instructions with any bound are refused on AArch64 -/
namespace NistP.Small.A64
open Isa Isa.Core Isa.X86

def ms : List Mode := [(280, 0)]
/-- The dump with the bits k flipped in the first word of code c in the further program n -/
def flipped (n c k : Nat) : Dump := { Dumps.neon384 with extras := Dumps.neon384.extras.modify n fun l => l.modify (l.findIdx (· % 256 == c)) (· ^^^ k) }
def passes (d : Done) (i : Nat) (E : Dump) : Bool := (if i ∈ lifts then handPasses else programPasses) base baseBefore baseUnder base0 base8 base16 setup384 d E ms i
def digests (d : Done) (also : List Nat → List Nat) : Bool :=
  let E := Dumps.neon384.strided 32; let k := { eight E with also := also (eight E).also }
  runPasses base baseBefore baseUnder base0 base8 base16 setup384 d k (·.run 98) E ms (guess base setup384 d E ms k (·.run 98))

found taken_runs : List Bool := digests further384 id :: overPasses base setup384 wider384 Dumps.neon384 ms 38 :: [20, 23, 38].map (passes further384 · Dumps.neon384)
example : taken_runs = .replicate 5 true := rfl
/-! The bound p for n, x stored for another number, a sum for a difference and the reverse; the run that reads eight digests writes more than T2 -/
found refused : List Bool := digests further384 List.tail ::
  [(20, 0, 1, 40 * 2 ^ 48), (20, 0, 3, 30 * 2 ^ 32), (20, 0, 15, 1), (23, 1, 14, 1), (38, 19, 14, 1), (38, 19, 1, 40 * 2 ^ 48)].map fun (i, n, c, k) => passes further384 i (flipped n c k)
example : refused = .replicate 7 false := rfl

#eval show IO Unit from do
  let lines := (include_str "../A64/machine.S").splitOn "\n"
  let dir ← IO.FS.createTempDir
  for (label, old, new, k) in [("END", "?", "", true), ("END", "?", "", false), ("CHECK", "ccmp", "nop", true), ("CHECK", "sbcs", "nop", true), ("reduce", "csel", "nop", false), ("reduce", "sbcs", "nop", false)] do
    let a := lines.idxOf s!"Lm_{label}:"
    IO.FS.writeFile (dir / "m.S") ("\n".intercalate (lines.set (a + (lines.drop a).findIdx (·.trimAscii.startsWith old)) ("  " ++ new)))
    let p := only plain (← readFiles [(dir / "m.S").toString] (a64 := true)).prog
    if ((Done.start setup384.table []).units (orBound setup384) p [(boundJob p k, [], .inr k)]).isSome != (old == "?") then throw (IO.userError s!"{label} {old}: wrong verdict")

end NistP.Small.A64
