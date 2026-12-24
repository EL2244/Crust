import MoulinProg.Keep
/-! Tool: prints to C a program that holds no secret. It skips the type check for secrets and the erasure after a call. No theorem uses it. -/
namespace Threshold.Lang.Plain

def bare : List String → List String
  | a :: b :: l => if b.startsWith "  burn(" then bare l else a :: bare (b :: l)
  | l => l
def files (P : Program) : List (String × String) :=
  [("prog.h", Keep.keeps (C.header P)), ("prog.c", "\n".intercalate (bare ((Keep.keeps (C.source P)).splitOn "\n"))), ("prog_procs.c", C.dispatch P)]
/-- write DIR prints the files; run: the interpreter. -/
def main (program : List Proc) (args : List String) : IO UInt32 := do
  let P ← IO.ofExcept (Program.check program [])
  match args with
  | ["write", dir] =>
    IO.FS.createDirAll dir
    for (f, s) in files P do IO.FS.writeFile (dir / f : System.FilePath) s
    pure 0
  | _ => Gen.tool P args
end Threshold.Lang.Plain
