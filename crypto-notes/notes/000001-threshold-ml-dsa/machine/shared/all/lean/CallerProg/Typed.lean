import MoulinProg.Keep
/-! Tool: prints to C alone, with the type check for secrets and the erasure after a call. No theorem uses it. -/
namespace Threshold.Lang.Typed

/-- write DIR prints the files; run: the interpreter. -/
def main (program : List Proc) (args : List String) : IO UInt32 := do
  for p in program do unless p.entryChecked do throw (IO.userError s!"{p.head.name}: the type check fails")
  let P ← IO.ofExcept (Program.check program [])
  match args with
  | ["write", dir] =>
    IO.FS.createDirAll dir
    for (f, s) in [("prog.h", C.header P), ("prog.c", C.source P)] do IO.FS.writeFile (dir / f : System.FilePath) (Keep.keeps s)
    pure 0
  | _ => Gen.tool P args
end Threshold.Lang.Typed
