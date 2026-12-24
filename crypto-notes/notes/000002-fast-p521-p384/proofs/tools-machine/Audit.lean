import Lean
import Isa.Text
import Isa.Forks
import Isa.Source
import NistP.Edge.Include
/-! Run by audit.py.  This text is read with the model and the parsers alone; the modules of the package are loaded
while it runs (which also shows that no name is defined twice), so that their macros, instances and names don't change what it does. -/
open Lean Meta Elab Command

def modOf (env : Environment) (c : Name) : Name :=
  match env.getModuleIdxFor? c with
  | some i => env.header.modules[i.toNat]!.module
  | none => .anonymous

unsafe def constantImpl (α) (env : Environment) (type : Expr) (c : Name) : IO α :=
  if (env.find? c).any (·.type == type) then IO.ofExcept (env.evalConst α {} c) else throw (IO.userError s!"no constant {c} of this type")
/-- What compiled code has for a constant. -/
@[implemented_by constantImpl] opaque constant (α) (env : Environment) (type : Expr) (c : Name) : IO α

/-- One line of the report, whatever names and paths hold; control characters in them are a finding. -/
def say (s : String) : IO Unit :=
  let t := s.map fun c => if c.toNat < 32 then '?' else c
  IO.println (if t == s || t.startsWith "AUDIT" then t else "AUDIT control characters: " ++ t)

/-- Written in the source, not made by a tactic, an elaborator or the compiler. -/
def written (c : Name) : MetaM Bool := return (← findDeclarationRangesCore? c).isSome

def nativeAxiom (ci : ConstantInfo) : Bool :=
  match ci.name, ci.type.eq? with
  | .str (.str (.str _ "_native") k) a, some (t, l, r) =>
    (k == "native_decide" || k == "bv_decide") && a.startsWith "ax_" && t.isConstOf ``Bool && r.isConstOf ``Bool.true &&
      (k != "native_decide" || l.isAppOf ``Decidable.decide)
  | _, _ => false

/-- Each program against a new reading of its files, and its branches. -/
def again (env : Environment) (l : List (Name × Bool × List String)) : IO Unit := do
  let ts ← l.mapM fun (n, a64, fs) => IO.asTask do
    let (r, p) := ((← Isa.Core.readFiles fs false a64).prog, ← constant Isa.Core.Program env (mkConst ``Isa.Core.Program) n)
    return [s!"SAME {n} {r.code == p.code && r.data == p.data && r.labels == p.labels}"] ++
      if Isa.forks p then [] else [s!"AUDIT a branch to the next instruction: {n} in {modOf env n}"]
  for (t, n, _) in ts.zip l do
    for s in (match t.get with | .ok s => s | .error e => [s!"AUDIT not read again ({(toString e).take 200}): {n} in {modOf env n}"]) do say s

/-- Each table that `asm_words` has read against the data that the parser of assembly finds at its label. -/
def wordsAgain (env : Environment) (l : List (Name × String × String)) : IO Unit := do
  for (n, f, label) in l do
    let r ← IO.ofExcept (Isa.Core.parseFiles [(true, ← IO.FS.readFile f)] true)      -- one file of several: other symbols stay open
    let w := (← constant (List Isa.W) env (toTypeExpr (List Isa.W)) n).toArray
    let byte (a : Array Isa.W) (i : Nat) := (a.getD (i / 8) 0).toNat >>> (8 * (i % 8)) % 256
    let same := (r.dataLabels.lookup label).any fun (j, o) =>
      let d := r.prog.data.getD j default
      let a := d.words.toArray
      o + 8 * w.size ≤ d.size && (List.range (8 * w.size)).all fun i => byte w i == byte a (o + i)
    say s!"WORDS {n} {same}"

/-- Each program that `c_program` has read under its switches, and each list of texts of `c_texts` (no switches), against the files. -/
def textsAgain (env : Environment) (l : List (Name × Option String × List String)) : IO Unit := do
  for (n, switches, fs) in l do
    let texts ← fs.mapM fun (f : String) => return (NistP.Edge.C.fileName f, ← IO.FS.readFile f)
    let same ← match switches with
      | some s => do pure (NistP.Edge.cProgram s texts == (← constant NistP.Edge.Program env (mkConst ``NistP.Edge.Program) n))
      | none => do pure (texts == (← constant (List (String × String)) env (toTypeExpr (List (String × String))) n))
    say s!"SAME {n} {same}"

def mine (m : Name) : Bool := [`NistP, `Isa, `Standards, `Forms, `Theorems].contains m.getRoot

def ours (env : Environment) : List (ModuleData × Name) := (env.header.moduleData.zip env.header.moduleNames).toList.filter fun (_, m) => mine m

/-- A hash of 64 bits of a term, whole numbers included. -/
partial def termHash (e : Expr) : StateM (Std.HashMap Expr UInt64) UInt64 := do
  if let some h := (← get)[e]? then return h
  let h ← match e with
    | .app f a => pure (mixHash 1 (mixHash (← termHash f) (← termHash a)))
    | .lam _ t b _ => pure (mixHash 2 (mixHash (← termHash t) (← termHash b)))
    | .forallE _ t b _ => pure (mixHash 3 (mixHash (← termHash t) (← termHash b)))
    | .letE _ t v b _ => pure (mixHash 4 (mixHash (← termHash t) (mixHash (← termHash v) (← termHash b))))
    | .mdata _ b => termHash b
    | .proj s i b => pure (mixHash (hash (s, i)) (← termHash b))
    | e => pure (hash e.dbgToString)
  modify (·.insert e h)
  return h

/-- A hash of a constant with all of ours that its type names, and its value if it is no theorem.  Mutual blocks count as one. -/
partial def meaning (env : Environment) (seen : IO.Ref (Std.HashMap Name UInt64)) (c : Name) : IO UInt64 := do
  let some ci := env.find? c | return hash c
  unless mine (modOf env c) do return hash c
  let head := match ci with
    | .ctorInfo v => v.induct
    | .recInfo v => v.all.head!
    | _ => c
  let block := match env.find? head with
    | some (.inductInfo v) => v.all.flatMap fun i => match env.find? i with | some (.inductInfo w) => i :: w.ctors | _ => [i]
    | some (.defnInfo v) => v.all
    | _ => [head]
  if let some h := (← seen.get)[block.head!]? then return mixHash h (hash c)
  seen.modify (·.insert block.head! 0)
  let mut h : UInt64 := 7
  for b in block do
    let some bi := env.find? b | continue
    if Compiler.getImplementedBy? env b == some (b ++ `search) then say s!"UNDER {b}"
    let code := (((Compiler.getImplementedBy? env b).toList ++ [Compiler.mkUnsafeRecName b]).filter env.contains).map mkConst
    for e in bi.type :: (if bi matches .thmInfo _ then [] else (bi.value? (allowOpaque := true)).toList ++ (if bi matches .opaqueInfo _ then code else [])) do
      h := mixHash h ((termHash e).run' {})
      for u in e.getUsedConstants do
        unless block.contains u do h := mixHash h (← meaning env seen u)
  seen.modify (·.insert block.head! h)
  return mixHash h (hash c)

def constants (l : List (ModuleData × Name)) : MetaM Unit := do
  let env ← getEnv
  let std := [``propext, ``Classical.choice, ``Quot.sound]
  let cs := Compiler.CSimp.ext.getState env
  let seen ← IO.mkRef {}
  for (d, m) in l do
    say s!"EXT {m} {(d.entries.filter (·.2.size > 0)).toList.map (·.1)}"
    for ci in d.constants do
      let c := ci.name
      if (ci.value? (allowOpaque := true)).any (·.getUsedConstants.contains ``sorryAx) then say s!"AUDIT sorry {c} in {modOf env c}"
      if (ci.type :: (ci.value? (allowOpaque := true)).toList).any (·.getUsedConstants.any [``Lean.ofReduceBool, ``Lean.ofReduceNat, ``Lean.trustCompiler].contains) then say s!"AUDIT reduction by the compiler {c} in {m}"
      if let some doc ← findSimpleDocString? env c (includeBuiltin := false) then if doc.trimAsciiStart.startsWith "STATUS:" then
        say s!"STATUS {privateToUserName c} {mixHash (hash doc) (← meaning env seen c)} {(← collectAxioms c).toList}"
      if (getExportNameFor? env c).isSome || isExtern env c then say s!"AUDIT export or extern {c} in {modOf env c}"
      if (Compiler.isUnsafeRecName? c).isSome && (← written c) then say s!"AUDIT code written for {c} in {modOf env c}"
      if !(ci matches .opaqueInfo _) && ((Compiler.getImplementedBy? env c).isSome || (getInitFnNameFor? env c).isSome) then
        say s!"{if Compiler.getImplementedBy? env c == some (c ++ `search) then "VALUE" else "AUDIT replaced definition"} {c} in {modOf env c}"
      unless ci matches .thmInfo _ do continue
      if cs.thmNames.contains c && (← collectAxioms c).any (!std.contains ·) then say s!"AUDIT csimp {c} in {modOf env c}"

/-- The axioms, and what compiled evaluations run. -/
def evaluations : MetaM Unit := do
  let env ← getEnv
  let cs := Compiler.CSimp.ext.getState env
  let mut (todo, nAx, nCs) : List Name × Nat × Nat := ([], 0, 0)
  for (d, m) in ours env do
    for ci in d.constants do
      let c := ci.name
      if ci matches .thmInfo _ && cs.thmNames.contains c then nCs := nCs + 1
      unless ci matches .axiomInfo _ do continue
      if nativeAxiom ci && modOf env c.getPrefix.getPrefix.getPrefix == modOf env c && (← findDeclarationRangesCore? c).any (fun r => r.range == r.selectionRange) then say s!"COMPILED {m}"; nAx := nAx + 1; todo := ci.type.getUsedConstants.toList ++ todo
      else say s!"AUDIT axiom {c} in {modOf env c}"
  let mut seen : NameSet := {}
  while !todo.isEmpty do
    let c := todo.head!
    todo := todo.tail!
    if seen.contains c then continue
    seen := seen.insert c
    let core := [`Init, `Std, `Lean].contains (modOf env c).getRoot
    if let some e := cs.map.find? c then todo := e.toDeclName :: todo
    if let some i := Compiler.getImplementedBy? env c then
      todo := i :: todo
      if !core then say s!"AUDIT implemented_by {c} in {modOf env c}"
    if isExtern env c then
      if !core then say s!"AUDIT extern {c} in {modOf env c}"
      continue
    let rec' := env.contains (Compiler.mkUnsafeRecName c)      -- the code of a partial or well-founded definition
    if rec' then todo := Compiler.mkUnsafeRecName c :: todo
    match env.find? c with
    | some (.defnInfo v) =>
      if v.safety != .safe && !core && (Compiler.isUnsafeRecName? c).isNone then say s!"AUDIT unsafe {c} in {modOf env c}"
      todo := v.value.getUsedConstants.toList ++ todo
    | some (.opaqueInfo v) =>
      if !core && (rec' || (IR.findEnvDecl env c).isSome || (getInitFnNameFor? env c).isSome) then say s!"{if rec' then "PARTIAL" else "AUDIT opaque"} {c} in {modOf env c}"
      todo := v.value.getUsedConstants.toList ++ todo
    | _ => pure ()
  say s!"COUNT {nAx} compiled evaluations, {seen.size} constants under them, {nCs} replacement rules of the compiler"

/-- The file names the modules, those of them that may run programs when they are loaded, the tables of words, the programs with their files and the readings of C.
The work can be shared: this is process `i` of `n`. -/
unsafe def main (args : List String) : IO Unit := do
  let [file, i, n] := args | throw (IO.userError "FILE I N")
  let share {α : Type} (l : List α) : List α := (l.zipIdx.filter (·.2 % n.toNat! == i.toNat!)).map (·.1)
  let (modules, commands, words, programs, texts) : Array Name × List Name × List (Name × String × String) × List (Name × Bool × List String) × List (Name × Option String × List String) ←
    IO.ofExcept (Json.parse (← IO.FS.readFile file) >>= fromJson?)
  for m in modules do
    let (d, region) ← readModuleData (← findOLean m)
    let runs := d.entries.any fun e => e.1 == `Lean.regularInitAttr && e.2.size > 0
    region.free
    if runs && !commands.contains m then say s!"AUDIT nothing is loaded: an initializer in {m}"; return
  enableInitializersExecution
  let env ← importModules (modules.map ({ module := · })) {} (loadExts := true)
  let run (x : MetaM Unit) : IO Unit := discard <| x.toIO { fileName := "audit", fileMap := default, maxHeartbeats := 0 } { env }
  if i == "0" then
    for s in Isa.sourceExt.getState env do say s!"SOURCE {s.module} {s.path} {s.size} {s.sum}"
    run evaluations
  run (constants (share (ours env)))
  again env (share programs)
  wordsAgain env (share words)
  textsAgain env (share texts)
  say s!"DONE {i}"
