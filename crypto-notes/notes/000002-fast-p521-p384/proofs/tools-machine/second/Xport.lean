import Export
open Lean

/-!
xport MODULE [TIER] [BIG]: writes to standard output, in lean4export's format, the module's own constants and what they
rest on, for nanoda_bin as changed by nanoda.edits. Lean4export's own library writes every line; this file chooses what.

The file has two parts, each opened by a metadata line. The first holds the constants of other modules that the module
uses ("given"); the patched checker reads them but does not check them. The second holds the module's own constants,
which it checks. A given theorem is written as an axiom with the theorem's statement, as is a given opaque constant and,
at tier 0, a given definition whose value has more than BIG distinct terms (default 20000). Tier 1 writes every given
definition with its value, tier 2 also every given theorem with its proof. second.py checks, from the lines that the
checker reads, that every given constant was checked in a module that this one imports, with the same statement (for an
axiom line) or the same definition.

The last line, {"end": ...}, counts what was written; second.py takes it off before the checker reads the file.
Unsafe and partial constants are not written, as in lean4export. An own theorem that another module declares too (as
Lean's import allows for theorems of one statement) is counted as a duplicate and taken from that module.
xport --closure MODULE.. prints the modules that the modules import, themselves included.
-/

/-- Has e at least budget distinct terms? -/
partial def atLeast (e : Expr) (budget : Nat) : Bool := Id.run do
  let mut seen : Std.HashSet Expr := {}
  let mut todo := #[e]
  while h : todo.size > 0 do
    let x := todo.back
    todo := todo.pop
    if seen.contains x then continue
    seen := seen.insert x
    if seen.size ≥ budget then return true
    match x with
    | .app f a => todo := todo.push f |>.push a
    | .lam _ t b _ | .forallE _ t b _ => todo := todo.push t |>.push b
    | .letE _ t v b _ => todo := todo.push t |>.push v |>.push b
    | .mdata _ b | .proj _ _ b => todo := todo.push b
    | _ => pure ()
  return false

structure Opts where
  tier : Nat
  big : Nat
  own : NameSet
  hidden : IO.Ref Nat
  stated : IO.Ref Nat

def axiomLine (c : Name) (ci : ConstantInfo) : M Unit := do
  modify fun st => { st with visitedConstants := st.visitedConstants.insert c }
  IO.println (Json.mkObj [("axiom", Json.mkObj [("name", ← dumpName c), ("levelParams", ← dumpUparams ci.levelParams),
    ("type", ← dumpExpr ci.type), ("isUnsafe", false)])]).compress

/-- The names and terms of an inductive block: its types, constructors and recursors. -/
def block (all : List Name) : M (NameSet × Array Expr) := do
  let env := (← read).env
  let mut names : NameSet := {}
  let mut exprs : Array Expr := #[]
  for i in all do
    let some (.inductInfo iv) := env.find? i | throw <| IO.userError s!"xport: {i} is no inductive type"
    names := names.insert i
    exprs := exprs.push iv.type
    for k in iv.ctors do
      let some ck := env.find? k | throw <| IO.userError s!"xport: there is no {k}"
      names := names.insert k
      exprs := exprs.push ck.type
    for r in ((← get).recursorMap.find? i).getD {} do
      let some (.recInfo rv) := env.find? r | throw <| IO.userError s!"xport: {r} is no recursor"
      names := names.insert r
      exprs := exprs.push rv.type
      for rule in rv.rules do exprs := exprs.push rule.rhs
  return (names, exprs)

mutual
/-- Writes a constant of another module, after what it rests on. -/
partial def given (o : Opts) (c : Name) : M Unit := do
  if (← get).visitedConstants.contains c || o.own.contains c then return
  let some ci := (← read).env.find? c | throw <| IO.userError s!"xport: there is no {c}"
  if ci.isUnsafe || ci.isPartial then return
  match ci with
  | .thmInfo v =>
    if o.tier < 2 then
      deps o v.type; o.stated.modify (· + 1); axiomLine c ci
    else
      deps o v.type; deps o v.value; dumpConstant c
  | .opaqueInfo v => deps o v.type; o.stated.modify (· + 1); axiomLine c ci
  | .defnInfo v =>
    if o.tier == 0 && atLeast v.value o.big then
      deps o v.type; o.hidden.modify (· + 1); axiomLine c ci
    else
      deps o v.type; deps o v.value; dumpConstant c
  | .axiomInfo v => deps o v.type; dumpConstant c
  | .quotInfo _ => given o ``Eq; dumpConstant c
  | .ctorInfo v => given o v.induct
  | .recInfo v => given o v.all.head!
  | .inductInfo v =>
    let (names, exprs) ← block v.all
    for e in exprs do
      for d in e.getUsedConstants do
        unless names.contains d do given o d
    dumpConstant v.all.head!

partial def deps (o : Opts) (e : Expr) : M Unit := do
  for d in e.getUsedConstants do given o d
end

/-- The constants that an own constant names. -/
def uses (ci : ConstantInfo) : Array Name :=
  match ci with
  | .recInfo v => v.type.getUsedConstants ++ v.rules.toArray.flatMap (·.rhs.getUsedConstants)
  | .ctorInfo v => v.type.getUsedConstants
  | .inductInfo v => v.type.getUsedConstants
  | _ => ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]

def main (args : List String) : IO UInt32 := do
  if args.head? == some "--closure" then
    -- the modules that these import, in the order of the import
    initSearchPath (← findSysroot)
    let env ← importModules (args.tail.toArray.map fun m => { module := m.toName }) {}
    for n in env.header.moduleNames do IO.println n
    return 0
  let (m, tier, big) ← match args with
    | [m] => pure (m, 0, 20000)
    | [m, t] => pure (m, t.toNat!, 20000)
    | [m, t, b] => pure (m, t.toNat!, b.toNat!)
    | _ => throw <| IO.userError "usage: xport MODULE [TIER] [BIG]"
  let m := m.toName
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := m }] {}
  let some idx := env.getModuleIdx? m | throw <| IO.userError s!"xport: {m} was not imported"
  let data := env.header.moduleData[idx.toNat]!
  let mut own : NameSet := {}
  let mut dups : Nat := 0
  let mut left : Nat := 0
  let mut ordered : Array Name := #[]
  for c in data.constNames, ci in data.constants do
    if env.getModuleIdxFor? c != some idx then
      dups := dups + 1      -- another module's copy is the one in the environment
    else if ci.isUnsafe || ci.isPartial then
      left := left + 1
    else
      own := own.insert c
      ordered := ordered.push c
  let o : Opts := { tier, big, own, hidden := ← IO.mkRef 0, stated := ← IO.mkRef 0 }
  let mut wanted : NameSet := {}
  for c in data.constNames, ci in data.constants do
    if own.contains c then
      for d in uses ci do
        unless own.contains d do wanted := wanted.insert d
  let (givenCount, ownCount) ← M.run env do
    initState env []
    dumpMetadata
    -- what literals rest on, so that it is written among the given constants
    for c in [``Nat, ``Char.ofNat, ``String.ofList] do
      if env.contains c then given o c
    for c in wanted do given o c
    let g := (← get).visitedConstants.size
    dumpMetadata
    for c in ordered do dumpConstant c
    return (g, (← get).visitedConstants.size - g)
  let imports := data.imports.map (toString ·.module)
  IO.println (Json.mkObj [("end", Json.mkObj [("module", toString m), ("tier", tier), ("own", ordered.size),
    ("written", ownCount), ("given", givenCount), ("stated", ← o.stated.get), ("hidden", ← o.hidden.get),
    ("duplicates", dups), ("unsafe", left), ("imports", toJson imports)])]).compress
  (← IO.getStdout).flush
  return 0
