import Lang.PrintC
import Lang.Types
/-! Tool: prints a program to C. No theorem uses it. -/
namespace MlDsa.Lang.Gen

/-- The files under the output folder. -/
def files (P : Program) : List (String × String) := [("c/mldsa.h", C.header P), ("c/mldsa.c", C.source P)]

/-- write DIR: prints the files; same DIR: exit 0 if the files in DIR are the printed ones. -/
def tool (P : Program) (args : List String) : IO UInt32 := do
  match args with
  | ["write", dir] =>
    for (f, s) in files P do
      let path : System.FilePath := dir / f
      IO.FS.createDirAll (path.parent.getD ".")
      IO.FS.writeFile path s
    pure 0
  | ["same", dir] =>
    let mut code := 0
    for (f, s) in files P do
      let path : System.FilePath := dir / f
      if !(← path.pathExists) || (← IO.FS.readFile path) != s then IO.println s!"differs: {f}"; code := 1
    pure code
  | _ => IO.println "write DIR | same DIR"; pure 2

/-- The printer rests on both checks: it lets public values branch. -/
def main (entries extra : List Proc) (args : List String) : IO UInt32 := do
  for p in entries do unless p.entryChecked do throw (IO.userError s!"{p.head.name}: the type check fails")
  for p in extra do unless p.checked do throw (IO.userError s!"{p.head.name}: the type check fails")
  tool (← IO.ofExcept (Program.check entries extra)) args

end MlDsa.Lang.Gen
