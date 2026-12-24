import Lang.PrintC
import Lang.PrintRust
import Lang.Interp
import Lang.Types
/-! Tool: prints a program to C and Rust, or runs it in the interpreter. No theorem uses it. -/
namespace Threshold.Lang.Gen

/-- The files under the output folder. -/
def files (P : Program) : Chk (List (String × String)) := do
  pure [("c/prog.h", C.header P), ("c/prog.c", C.source P), ("c/prog_procs.c", C.dispatch P), ("manifest.json", C.manifest P),
    ("rust/Cargo.toml", Rust.cargo), ("rust/src/lib.rs", ← Rust.source P), ("rust/src/procs.rs", Rust.dispatch P)]

/-- write DIR: prints the files; same DIR: exit 0 if the files in DIR are the printed ones; run [leak]: the interpreter on stdin. -/
def tool (P : Program) (args : List String) : IO UInt32 := do
  match args with
  | ["write", dir] =>
    for (f, s) in ← IO.ofExcept (files P) do
      let path : System.FilePath := dir / f
      if let some folder := path.parent then IO.FS.createDirAll folder
      IO.FS.writeFile path s
    pure 0
  | ["same", dir] =>
    let mut code := 0
    for (f, s) in ← IO.ofExcept (files P) do
      let path : System.FilePath := dir / f
      if !(← path.pathExists) || (← IO.FS.readFile path) != s then IO.println s!"differs: {f}"; code := 1
    pure code
  | "run" :: rest => Interp.main P rest; pure 0
  | _ => IO.println "write DIR | same DIR | run [leak]"; pure 2

/-- The printers rest on both checks: they let public values branch. -/
def main (entries extra : List Proc) (args : List String) : IO UInt32 := do
  for p in entries do unless p.entryChecked do throw (IO.userError s!"{p.head.name}: the type check fails")
  for p in extra do unless p.checked do throw (IO.userError s!"{p.head.name}: the type check fails")
  tool (← IO.ofExcept (Program.check entries extra)) args

end Threshold.Lang.Gen
