import Lang.Gen
/-! Prints a program whose entries work in place. Every path of such an entry ends with a commit and a reply, so the arrays pub and
sec are the store, and the printed entries leave them as they are. No theorem uses it. -/
namespace Threshold.Lang.Keep

def keeps (s : String) : String :=
  let drop (l : String) := ["  wipe(pub, pub_len);", "  wipe(sec, sec_len);", "  if (pub_len != 0) pub[0] = 255;", "    wipe(pub_);", "    wipe(sec);",
    "    if let Some(b) = pub_.first_mut() { *b = 255; }"].contains l
  let s := (s.replace "returns 1 when the store is durable; on 0 the entry ends at once" "reads nothing and returns 1; it is no veto").replace
    "Writes the store atomically. True: it is durable. False: the entry ends at once." "Reads nothing and returns true; it is no veto."
  ("\n".intercalate ((s.splitOn "\n").filter (!drop ·))).replace "An entry zeroes pub and sec when it ends: the store is what the last commit was given."
    "An entry leaves its store in pub and sec: the last commit was given these arrays as they are. A store on which a call has not returned is never used again. Pointers given to reply hold until it returns."
/-- write DIR, same DIR, run: as Gen.tool. -/
def main (program : List Proc) (args : List String) : IO UInt32 := do
  for p in program do unless p.entryChecked do throw (IO.userError s!"{p.head.name}: the type check fails")
  let P ← IO.ofExcept (Program.check program [])
  match args with
  | ["write", dir] =>
    for (f, s) in ← IO.ofExcept (Gen.files P) do
      let path : System.FilePath := dir / f
      IO.FS.createDirAll (path.parent.getD ".")
      IO.FS.writeFile path (keeps s)
    pure 0
  | ["same", dir] =>
    let mut code := 0
    for (f, s) in ← IO.ofExcept (Gen.files P) do
      let path : System.FilePath := dir / f
      if !(← path.pathExists) || (← IO.FS.readFile path) != keeps s then IO.println s!"differs: {f}"; code := 1
    pure code
  | _ => Gen.tool P args
end Threshold.Lang.Keep
