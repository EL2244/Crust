import Lean
/-!
`lake env lean --run scripts/Basis.lean > BASIS.txt`, after a complete build, prints the theorems of `statements.txt` whose statement unfolds to an opaque constant:
a `partial` definition, or `repeatM.impl`, the loop behind `while`.

NistP/Small, NistP/GoSmall and what imports them are left to `basis.py`, whose reports are `expected.txt` in the two folders.

A statement is the type of a theorem. Below it, definitions are followed through types and values, theorems and opaque constants through types only.
-/
open Lean

def moduleOf (env : Environment) (c : Name) : Name :=
  match env.getModuleIdxFor? c with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

def ours (env : Environment) (c : Name) : Bool := [`NistP, `Isa, `Standards, `Forms, `Theorems].contains (moduleOf env c).getRoot

/-- The members of an inductive family, with their constructors; for other constants, nothing. -/
def family (env : Environment) (c : Name) : List Name :=
  match env.find? c with
  | some (.inductInfo v) => v.all.flatMap fun i => match env.find? i with | some (.inductInfo w) => i :: w.ctors | _ => [i]
  | _ => []

/-- The constants directly under `c`. A family is entered through its first member, so the graph has no cycle. -/
def under (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.ctorInfo v) => #[v.induct]
  | some (.recInfo v) => #[v.all.head!]
  | some (.inductInfo v) =>
    if v.all.head! != c then #[v.all.head!] else
    let f := family env c
    (f.toArray.flatMap fun x => ((env.find? x).map (·.type.getUsedConstants)).getD #[]).filter (!f.contains ·)
  | some (.defnInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
  | some i => i.type.getUsedConstants
  | none => #[]

/-- For each constant under the roots, the set of opaque constants under it, as bits that index `found`. -/
def opaques (env : Environment) (roots : Array Name) : Std.HashMap Name Nat × Array Name := Id.run do
  let mut bits : Std.HashMap Name Nat := {}
  let mut found := #[]
  let mut todo : Array (Name × Option (Array Name)) := roots.map (·, none)
  while h : todo.size > 0 do
    let (c, below) := todo[todo.size - 1]
    todo := todo.pop
    match below with
    | none =>
      if bits.contains c then continue
      let u := under env c
      bits := bits.insert c 0
      todo := todo.push (c, some u) ++ (u.filter (!bits.contains ·)).map (·, none)
    | some u =>
      let mut b := u.foldl (fun b x => b ||| bits.getD x 0) 0
      if env.find? c matches some (.opaqueInfo _) then
        b := b ||| 1 <<< found.size
        found := found.push c
      bits := bits.insert c b
  return (bits, found)

/-- Our constants under the roots, as far as `keep` holds. -/
def closure (env : Environment) (roots : Array Name) (keep : Name → Bool := fun _ => true) : Array Name := Id.run do
  let mut seen : NameSet := {}
  let mut out := #[]
  let mut todo := roots
  while h : todo.size > 0 do
    let c := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains c || !ours env c || !keep c then continue
    seen := seen.insert c
    out := out.push c
    todo := todo ++ under env c ++ (family env c).toArray
  return out

def sourceOf (m : Name) : System.FilePath := "/".intercalate (m.components.map toString) ++ ".lean"

def tally (l : Array String) : Array (String × Nat) :=
  (l.foldl (fun (m : Std.HashMap String Nat) s => m.insert s (m.getD s 0 + 1)) {}).toArray.qsort (·.1 < ·.1)

def pad (n : Nat) : String := "".pushn ' ' (6 - (toString n).length) ++ toString n

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let files := (← System.FilePath.walkDir "NistP").filter (·.extension == some "lean")
  let all := files.map fun f => (f.withExtension "").components.foldl Name.mkStr .anonymous
  let mut apart : NameSet := .ofArray (all.filter fun m => [`NistP.Small, `NistP.GoSmall].any (·.isPrefixOf m))
  let rest ← (all.filter (!apart.contains ·)).mapM fun m => do
    pure (m, (← IO.FS.lines (sourceOf m)).filterMap fun l => if l.startsWith "import " then (l.splitOn " ")[1]?.map String.toName else none)
  for _ in rest do
    let more := rest.filter fun (m, l) => !apart.contains m && l.any apart.contains
    if more.isEmpty then break
    apart := more.foldl (fun s x => s.insert x.1) apart
  let modules := all.filter (!apart.contains ·)
  let env ← importModules (modules.map ({ module := · })) {}
  let mut hidden : NameMap Name := {}
  for (d, m) in env.header.moduleData.zip env.header.moduleNames do
    if m.getRoot == `NistP then
      for c in d.constNames do
        if isPrivateName c then hidden := hidden.insert (privateToUserName c) c
  let reported := ((← IO.FS.lines ".lake/status.Small.txt") ++ (← IO.FS.lines ".lake/status.GoSmall.txt")).foldl (fun (s : NameSet) l => s.insert (l.splitOn " ")[1]!.toName) {}
  let names := ((← IO.FS.lines "statements.txt").map fun l => (l.splitOn " ")[1]!.toName).filter (!reported.contains ·)
  let theorems := names.map fun n => if env.contains n then n else hidden.getD n n
  for n in theorems do
    unless env.contains n do throw (IO.userError s!"not built: {n}")

  let (bits, found) := opaques env theorems
  let area (t : Name) := ".".intercalate (((moduleOf env t).components.extract 1 3).map toString)
  let holds (t : Name) (i : Nat) : Bool := (bits.getD t 0).testBit i
  IO.println s!"# Opaque constants under the {theorems.size} statements\n"
  for (c, (i : Nat)) in found.zipIdx.qsort (fun a b => (privateToUserName a.1).toString < (privateToUserName b.1).toString) do
    let l := theorems.filter fun t => holds t i
    IO.println s!"{pad l.size}  {privateToUserName c}  {(tally (l.map fun t => (moduleOf env t).components[1]!.toString)).toList}"
  let mine := found.zipIdx.filter fun (c, _) => ours env c
  let loop := (found.findIdx? (privateToUserName · == `repeatM.impl)).getD found.size
  let onMine := theorems.filter fun t => mine.any (holds t ·.2)
  let onLoop := theorems.filter fun t => holds t loop && !mine.any (holds t ·.2)
  for (title, l) in [("over a partial or opaque definition of ours", onMine), ("over a while loop and none of those", onLoop)] do
    IO.println s!"\n# Statements {title}: {l.size}\n"
    for (a, n) in tally (l.map area) do IO.println s!"{pad n}  {a}"
  IO.println "\n# Our definitions that hold the loops, with what they call\n"
  let entries := (closure env theorems (holds · loop)).filterMap fun c =>
    ((under env c).find? fun x => !ours env x && holds x loop).map fun x => s!"{privateToUserName c}: {privateToUserName x}"
  for s in entries.qsort (· < ·) do IO.println s
  IO.println "\n# The statements\n"
  for t in (onMine ++ onLoop).qsort (fun a b => (privateToUserName a).toString < (privateToUserName b).toString) do
    let l := (mine.filter (holds t ·.2)).toList.map (fun x => toString (privateToUserName x.1)) ++ if holds t loop then ["while"] else []
    IO.println s!"{privateToUserName t}: {" ".intercalate l}"
