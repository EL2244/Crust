/-
match ALLOW CHALLENGE SOLUTION: the quick form of Comparator, on compiled modules and without its replay in the kernel.
It refuses a module of Challenge that declares anything but theorems proved by sorry alone and the parts of their statements, runs
Comparator's comparison of statements and its check of axioms on these theorems, and prints their names, then the modules
of the project that CHALLENGE imports and ALLOW does not list. It also refuses a name in Challenge that two of the open or enclosing
namespaces declare, since the reader cannot see which is meant, unless a line "name WRITTEN MEANT" of ALLOW says so.
-/
import Lake.Check.Axioms
import Lake.Check.Compare
import Lean.Environment
import Lean.DeclarationRange
import Lean.Data.Lsp.Utf16
open Lean

/-- The modules that m imports, with their contents. Those of env are not read again. -/
partial def reach (env : Environment) (m : Name) : StateT (NameMap ModuleData) IO Unit := do
  if (← get).contains m then return
  let data ← match env.getModuleIdx? m with
    | some i => pure env.header.moduleData[i]!
    | none => (·.1) <$> readModuleData (← findOLean m)
  modify (·.insert m data)
  for i in data.imports do reach env i.module

/-- The proof is sorry, under the binders of the statement. -/
partial def isOpen : Expr → Bool
  | .lam _ _ b _ | .mdata _ b => isOpen b
  | e => e.isAppOf ``sorryAx

/-- The names written in the module that more than one namespace in scope declares, with the constant that Lean took. -/
def unclear (known : Name → Bool) (m : Name) : IO (Array String) := do
  let text ← IO.FS.readFile (modToFilePath "." m "lean")
  let words (l : String) := (l.splitOn " ").filter (· != "")
  let opening (s : Array Name) (ws : List String) := ws.foldl (fun s w => s ++ s.map (· ++ w.toName)) s
  let mut scopes : Array Name := #[.anonymous]
  for l in text.splitOn "\n" do
    match words l with
    | ["namespace", n] => for c in n.toName.components do scopes := scopes.push (scopes.back! ++ c)
    | "open" :: ws => unless ws.contains "in" do scopes := opening scopes ws
    | _ => pure ()
  -- `open .. in` can stand anywhere in a line. It counts up to the end of the claim.
  let mut inLine := #[]
  let mut now := scopes
  for l in text.splitOn "\n" do
    let ws := ((words l).dropWhile fun w => w != "open" && w != "(open").drop 1
    if ws.contains "in" then now := opening now (ws.takeWhile (· != "in"))
    inLine := inLine.push now
    if (words l).getLast? == some "sorry" then now := scopes
  let refs ← IO.ofExcept <| Json.parse (← IO.FS.readFile ((← findOLean m).withExtension "ilean")) >>= (·.getObjVal? "references") >>= (·.getObj?)
  let mut out := #[]
  for ⟨k, v⟩ in refs.toArray do
    let .ok n := Json.parse k >>= (·.getObjVal? "c") >>= (·.getObjValAs? String "n") | continue
    for u in ← IO.ofExcept (v.getObjValAs? (Array (Array Json)) "usages") do
      let row ← IO.ofExcept u[0]!.getNat?
      let at_ := text.toFileMap.lspPosToUtf8Pos ⟨row, ← IO.ofExcept u[1]!.getNat?⟩
      if (at_.prev text).get text == '.' then continue  -- a field, found by its type
      let word := (String.Pos.Raw.extract text at_ text.rawEndPos).takeWhile fun c => isIdRest c || c == '.'
      let parts := ((word.toString.splitOn ".").takeWhile (· != "")).map Name.mkSimple
      let heads := (List.range parts.length).reverse.map fun i => (parts.take (i + 1)).foldl (· ++ ·) .anonymous
      let found := inLine[row]!.toList.filterMap fun s => (heads.find? fun h => known (s ++ h)).map fun h => (s ++ h, h.getNumParts)
      -- A name that covers less of the word than the one taken is no rival.
      let taken := (found.lookup n.toName).getD 0
      let found := ((found.filter (·.2 ≥ taken)).map (·.1)).eraseDups
      if (← IO.getEnv "WHY").isSome && found.length > 1 then IO.eprintln s!"{m}: {found}"
      let line := s!"name {word} {n}"
      if found.length > 1 && !out.contains line then out := out.push line
  return out

unsafe def main (args : List String) : IO UInt32 := do
  let [allow, c, s] := args | return 2
  initSearchPath (← findSysroot)
  let senv ← importModules #[{ module := s.toName }] {}
  let solution : LeanExport.ExportedEnv := { constMap := senv.constants.map₁, constOrder := #[] }
  let (_, mods) ← (reach senv c.toName).run {}
  -- A constant that both take from one file is one object, which compares at once.
  let common := senv.header.moduleNames.map mods.contains
  let shared (n : Name) := (senv.getModuleIdxFor? n).filter (common[·]!) |>.bind fun _ => senv.find? n
  let table := mods.foldl (init := {}) fun a _ data =>
    data.constants.foldl (init := a) fun a ci => a.insert ci.name ((shared ci.name).getD ci)
  let challenge : LeanExport.ExportedEnv := { constMap := table, constOrder := #[] }
  let mut bad := #[]
  let mut claims := #[]
  let mut lines := #[]
  let mut written : NameSet := {}
  let mut parts := #[]
  for (m, data) in mods do
    unless m.getRoot == `Challenge do continue
    for ci in data.constants do
      if let .thmInfo t := ci then if isOpen t.value then claims := claims.push t.name; lines := lines.push s!"claim {m} {t.name}"; continue
      parts := parts.push ci.name
    -- A part is made by Lean: it has no place in the source.
    for (x, es) in data.entries do if x.getString! == "declRangeExt" then
      for e in es do written := written.insert (unsafeCast e : Name × DeclarationRanges).1
  for n in parts do
    unless claims.any (·.isPrefixOf n) && n.isInternalDetail && !written.contains n do bad := bad.push s!"{n}: Challenge declares only theorems proved by sorry"
  if claims.isEmpty then bad := bad.push s!"{c} states nothing"
  if senv.header.moduleNames.any (·.getRoot == `Challenge) then bad := bad.push s!"{s} imports Challenge"
  let legal := #[``propext, ``Classical.choice, ``Quot.sound]
  -- sorry in a statement shows as an axiom of the solution, which has the same statement.
  for r in [Lake.Check.compareAt challenge solution claims #[] #[], Lake.Check.checkAxioms solution claims #[] legal] do
    if let .error e := r then bad := bad.push e
  let listed ← IO.FS.lines allow
  let mut used := #[]
  for (m, _) in mods do
    if m.getRoot == `Challenge && m != c.toName then used := used ++ (← unclear table.contains m)
  for l in used.toList.eraseDups do unless listed.contains l do bad := bad.push s!"two namespaces declare it: {l}"
  for l in listed do if l.startsWith "name " && !used.contains l then bad := bad.push s!"not needed: {l}"
  for b in bad do IO.eprintln s!"match: refused: {b}"
  lines.forM IO.println
  let allowed := (listed.filter (!·.startsWith "name ")).map String.toName
  for (m, _) in mods do
    if [`Sylvanite, `Meta, `Solution, `Cosim, `Standards, `Forms].contains m.getRoot && !allowed.any (·.isPrefixOf m) then IO.println s!"import {m}"
  return if bad.isEmpty then 0 else 1
