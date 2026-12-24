import Lean
/-! Reads compiled Lean files for mutants-short.py, with no import of them.

lean --run mutants-short.lean facts LIST: LIST names compiled files, one on each line. For each file it prints three lines:
the constants that it declares, those in the statements and proofs of its theorems, and those in the types and values of
its other constants. Only constants that the listed files declare are printed.

lean --run mutants-short.lean diff OLD NEW: prints the constants that NEW adds (A), that it lacks (R), whose type moved
(T), and whose value moved (V). The proof of a theorem is no value here. -/
open Lean

def facts (list : String) : IO Unit := do
  let mut files := #[]
  let mut own : NameHashSet := {}
  for f in ← IO.FS.lines list do
    let (d, _) ← readModuleData f
    own := d.constNames.foldl (·.insert ·) own
    files := files.push d
  let line (names : Array Name) := IO.println ("\t".intercalate ((names.filter own.contains).toList.map toString))
  for d in files do
    let mut proved : NameHashSet := {}
    let mut others : NameHashSet := {}
    for c in d.constants do
      if c matches .thmInfo _ then proved := c.getUsedConstantsAsSet.foldl (·.insert ·) proved
      else others := c.getUsedConstantsAsSet.foldl (·.insert ·) others
    line d.constNames
    line proved.toArray
    line others.toArray

def kind : ConstantInfo → Nat
  | .thmInfo _ => 0
  | .defnInfo v => if v.hints matches .abbrev then 1 else 2
  | .inductInfo v => 3 + v.ctors.length
  | _ => 3

def value (c : ConstantInfo) : Expr := (c.value? (allowOpaque := true)).getD c.type

def diff (old new : String) : IO Unit := do
  let read (f : String) : IO (Std.HashMap Name ConstantInfo) := do
    return (← readModuleData f).1.constants.foldl (fun m c => m.insert c.name c) {}
  let was ← read old
  let now ← read new
  for (n, _) in was do
    unless now.contains n do IO.println s!"R {n}"
  for (n, c) in now do
    match was[n]? with
    | none => IO.println s!"A {n}"
    | some b =>
      if !b.type.equal c.type || b.levelParams != c.levelParams || kind b != kind c then IO.println s!"T {n}"
      else if kind c != 0 && !(value b).equal (value c) then IO.println s!"V {n}"

def main : List String → IO UInt32
  | ["facts", list] => facts list *> pure 0
  | ["diff", old, new] => diff old new *> pure 0
  | _ => pure 2
