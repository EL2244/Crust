import Lean
import TCB.Observer
import NistP.Edge.Include
/-!
audit MODULE.. loads compiled modules and reports files that changed after a module read them, stored programs that
differ from a new reading of their files, and texts that differ from their files or are paired with another program. With --modules it also lists the modules that it loaded.
-/
open Lean Isa.Core Isa.X86

def moduleOf (env : Environment) (c : Name) : Name :=
  ((env.getModuleIdxFor? c).map fun i => env.header.modules[i.toNat]!.module).getD .anonymous

def own (m : Name) : Bool := [`Spec, `TCB, `Gen, `Witness, `Proof, `Challenge, `Solution].contains m.getRoot

/-- The elements of a stored list, which may go on in other definitions. -/
partial def elements (env : Environment) (e : Expr) (acc : Array Expr := #[]) : Option (Array Expr) :=
  if e.isAppOfArity ``List.cons 3 then elements env e.appArg! (acc.push e.appFn!.appArg!)
  else if e.isAppOfArity ``List.nil 1 then some acc
  else if e.isAppOfArity ``List.append 3 then (elements env e.appFn!.appArg! acc).bind (elements env e.appArg! ·)
  else match e.constName?.bind env.find? with
    | some (.defnInfo v) => elements env v.value acc
    | _ => none

/-- The stored term, not its compiled code, is the program. -/
def stores (env : Environment) (e : Expr) (q : Program) : Bool :=
  let same {α} [ToExpr α] (e : Expr) (l : List α) := elements env e == some (l.toArray.map toExpr)
  e.isAppOfArity ``Program.mk 3 && same (e.getArg! 0) q.code && same (e.getArg! 2) q.labels &&
    (elements env (e.getArg! 1)).any fun ds => ds.size == q.data.length && (ds.zip q.data.toArray).all fun (d, x) =>
      d.isAppOfArity ``Data.mk 3 && d.getArg! 0 == toExpr x.align && d.getArg! 1 == toExpr x.size && same (d.getArg! 2) x.words

deriving instance ToExpr for NistP.Edge.Code
deriving instance ToExpr for NistP.Edge.Func
deriving instance ToExpr for NistP.Edge.Program

/-- The term with the definitions of this package unfolded and numbers as plain literals. -/
partial def written (env : Environment) (e : Expr) : Expr := e.replace fun x =>
  if x.isAppOfArity ``OfNat.ofNat 3 && (x.getArg! 0).isConstOf ``Nat && (x.getArg! 1).isRawNatLit then some (x.getArg! 1)
  else match x.constName?.bind env.find? with
    | some (.defnInfo v) => if own (moduleOf env v.name) then some (written env v.value) else none
    | _ => none

/-- The lines `c_program N "switches" "file"` of a module: the name, the file, its reading and the switches. -/
def readings (m : Name) : IO (List (String × String × Option NistP.Edge.Program × String)) := do
  let source := System.mkFilePath (m.components.map toString) |>.addExtension "lean"
  ((← IO.FS.lines source).toList.filter (·.startsWith "c_program ")).mapM fun l => do
    let [head, switches, _, file, _] := l.splitOn "\"" | pure (l, "", none, "")
    let text ← IO.FS.readFile (source.parent.getD "." / file) <|> pure ""
    let r := open NistP.Edge in C.reading (C.switches switches) ((file, text) :: C.system)
    pure ((head.splitOn " ")[1]!, file, r.toOption.map (·.prog), switches)

/-- The lines `c_text N "file"` of a module: the name, the file and its text. -/
def texts (m : Name) : IO (List (String × String × String)) := do
  let source := System.mkFilePath (m.components.map toString) |>.addExtension "lean"
  ((← IO.FS.lines source).toList.filter (·.startsWith "c_text ")).mapM fun l => do
    let [head, file, _] := l.splitOn "\"" | pure (l, "", "")
    pure ((head.splitOn " ")[1]!, file, ← IO.FS.readFile (source.parent.getD "." / file) <|> pure "")

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let mods := (args.filter (!·.startsWith "--")).map String.toName
  let env ← importModules (mods.toArray.map ({ module := · })) {}      -- no code of the modules runs
  let bad ← IO.mkRef 0
  let say (s : String) : IO Unit := do bad.modify (· + 1); IO.println s
  let mine := env.constants.fold (init := #[]) fun a c ci => if own (moduleOf env c) then a.push (c, ci) else a
  if args.contains "--modules" then
    for m in env.header.moduleNames do if own m then IO.println s!"module {m}"
  let sources := ((Array.range env.header.moduleNames.size).flatMap (Isa.sourceExt.getModuleEntries env ·)).filter (own ·.module)
  for s in sources do
    let b ← IO.FS.readBinFile s.path <|> pure .empty
    if b.size != s.size || Isa.checksum b != s.sum then say s!"CHANGED {s.path} (read by {s.module})"
  let mut programs := 0
  for (c, ci) in mine do
    if ci.type.isConstOf ``Program && ci matches .defnInfo _ then
      let files := (sources.filter fun s => s.module == moduleOf env c && s.path.endsWith ".S").map (·.path)
      if files.isEmpty && (moduleOf env c).getRoot == `Witness then continue -- a control, written by hand
      let same ← files.anyM fun f => do
        pure (stores env ci.value! ((← readFiles [f] (a64 := (f.splitOn "/aarch64/").length > 1)).prog.seenBy PQ.observer))
      programs := programs + 1
      if !same then say s!"PROGRAM {c} is not a new reading of one of {files}"
  let mut textOf : Std.HashMap (Name × String) Name := {}      -- by directory and file
  let mut triples : Array (Name × Name × String × String) := #[]
  for m in (sources.filter (·.path.endsWith ".c")).toList.map (·.module) |>.eraseDups do
    let read ← readings m
    let texts ← texts m
    if read.length + texts.length != (sources.filter fun s => s.module == m && s.path.endsWith ".c").size then say s!"PROGRAM {m} reads C outside c_program and c_text"
    for (n, file, text) in texts do
      let stored := mine.filter fun (c, ci) => moduleOf env c == m && ci.type == toTypeExpr (List String) && c.getString! == n
      let pieces := (stored[0]?.bind fun c => elements env c.2.value!).bind (·.mapM fun | .lit (.strVal s) => some s | _ => none)
      unless stored.size == 1 && pieces.any (String.join ·.toList == text) do say s!"TEXT {n} of {m} is not {file}"
      textOf := textOf.insert (m.getPrefix, file) (stored[0]?.elim .anonymous (·.1))
    for (n, file, p, switches) in read do
      programs := programs + 1
      let stored := mine.filter fun (c, ci) => ci.type.isConstOf ``NistP.Edge.Program && moduleOf env c == m && c.getString! == n
      unless stored.size == 1 && p.any fun q => written env stored[0]!.2.value! == written env (toExpr q) do
        say s!"PROGRAM {n} of {m} is not a new reading of {file}"
      if m.getRoot == `Gen then triples := triples.push (stored[0]?.elim .anonymous (·.1), m.getPrefix, file, switches)
  -- the claim on the parser pairs each program of Gen with the text of its file; the headers are those of the files
  if let some (.defnInfo v) := env.find? `Challenge.reading then
    let listed := ((v.value.find? (·.isAppOf ``List.cons)).bind (elements env ·)).getD #[]
    let wanted := triples.map fun (p, d, file, switches) =>
      let (a, b) := (toTypeExpr (List String), mkConst ``NistP.Edge.Program)
      mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``String) (mkApp2 (mkConst ``Prod [0, 0]) a b) (toExpr switches)
        (mkApp4 (mkConst ``Prod.mk [0, 0]) a b (mkConst (textOf.getD (d, file) .anonymous)) (mkConst p))
    for e in listed do if !wanted.contains e then say s!"READING {e.appArg!.appArg!} is not paired with the text of its file"
    for e in wanted do if !listed.contains e then say s!"READING omits {e.appArg!.appArg!}"
  if let some (.defnInfo v) := env.find? ``NistP.Edge.C.system then
    for h in (elements env v.value).getD #[default] do
      let (.lit (.strVal n), .lit (.strVal t)) := (h.appFn!.appArg!, h.appArg!) | say "TEXT of a header"
      unless t == (← IO.FS.readFile s!"base/NistP/Edge/include/{(n.drop 1).dropEnd 1}" <|> pure "") do say s!"TEXT {n} is not the header"
  IO.println s!"{sources.size} files, {programs} programs, {← bad.get} findings"
  pure (if (← bad.get) == 0 then 0 else 1)
