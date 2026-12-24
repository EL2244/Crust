/-
lean --run Raw.lean DIR... -- MODULE... -- [CLASS=INSTANCE=PREFIX,...]...
Checks that the files of Gen (MODULE, with those of Model) define what Aeneas wrote (DIR, one for each crate: its unedited files, compiled).
Each constant of Aeneas's files must be in Gen with the same type and value, term by term (see `alike`),
every other constant being read by its name. Besides these and what Lean adds to them, Gen may declare only each CLASS, its INSTANCE
and scoped copies of that in Shipped, and may change nothing else in the files that import it. A constant of Gen whose first arguments
are CLASSes, each one needed, is read at unknown instances. An item that INSTANCE gives to a field of CLASS is read as that field, in constants
whose names start with no PREFIX; its own name starts with the first PREFIX. These constants use no other
item with the first PREFIX. At INSTANCE, Gen is then Aeneas's text.
Of an item that Aeneas leaves external (an axiom), only the type is compared;
it must be defined by another crate or, for code/ct, in Model, which declares names of code/ct only.
The file DIR/uses gets a line for each definition, with the constants that it mentions,
and DIR/binders one for each constant that is compared, with the names of its variables and fields.
-/
import Lean
open Lean

structure Ctx where
  raw : Std.HashMap Name ConstantInfo
  insts : List (Name × Name)
  crate : Name
  /-- For each constant of raw, what readMarks finds. -/
  marks : NameMap (List String) := {}
  /-- The items read as fields. -/
  fields : NameMap Expr := {}
  /-- The modules whose other items are out of reach. -/
  closed : List Name := []

abbrev M := ReaderT Ctx (StateRefT Environment IO)

def add (d : Declaration) : M Unit := do
  match (← get).addDeclCore 0 0 d none with
  | .ok env => set env
  | .error _ => throw (.userError s!"ill-typed when read in Gen: {d.getNames}")

/-- Aeneas repeats types and impls of another crate as crate.other.x. Gen keeps other.x only, if that is the same. -/
def home (env : Environment) (n : Name) : Name :=
  match n.components with
  | _ :: c :: _ => if !env.contains n && c.toString.startsWith "sylvanite_" then n.replacePrefix n.getRoot .anonymous else n
  | _ => n

/-- Made by Lean (a matcher, a proof, an instance whose name depends on the imports). raw.py refuses Rust items with such names. -/
def aux (n : Name) : Bool := n.isInternalDetail || ["instDiscriminant", "noConfusion"].any (n.getString!.startsWith ·)

/-- The instances that the constant n of Gen takes first: unknown ones, or those of the library. -/
partial def insts (n : Name) (ship := false) : M (Array Expr) := do
  let some ci := (← get).find? n | throw (.userError s!"{n} is not in Gen")
  let mut (args, t) := (#[], ci.type)
  repeat
    let .forallE _ (.const c []) b k := t | break
    unless k.isInstImplicit || n.getString! == "ctorIdx" do break  -- Lean's ctorIdx takes them in braces
    let some i := (← read).insts.lookup c | break
    let known := ship || (← get).isProjectionFn i
    args := args.push (← if known then mkAppN (mkConst i) <$> insts i ship else pure (mkConst (`_some ++ c))); t := b
  return args

/-- The type of the constant c of Gen at the instances that it takes first. -/
def typeAt (c : ConstantInfo) (ls : List Level) (args : Array Expr) : Expr :=
  ((c.instantiateTypeLevelParams ls).getForallBodyMaxDepth args.size).instantiateRev args

/-- A term of Gen and Aeneas's term read in Gen are the same, with the same names and kinds of binders. Definitional equality is not
enough: traces and step counts are read from the terms, and equal values can have different terms. Two differences pass: two proofs,
each a theorem or an application of one, and the names of auxiliary definitions (see aux), whose values are compared in their place,
without the names of variables, since Lean shares a matcher between definitions. -/
partial def alike (a b : Expr) (names := true) : M Bool := do
  let named (n m : Name) := !names || n.eraseMacroScopes == m.eraseMacroScopes
  let inside := alike (names := false)
  let alike := alike (names := names)
  let env ← get
  let (f, g) := (a.getAppFn, b.getAppFn)
  let copy := g.constName.getRoot == `_raw
  match env.find? f.constName, env.find? g.constName with
  | some (.thmInfo _), some (.thmInfo _) => return true
  | some (.thmInfo _), some (.axiomInfo _) => return copy
  | some (.defnInfo c), some (.defnInfo d) =>
    if copy then
      let (is, xs, ys) := (← insts c.name, a.getAppArgs, b.getAppArgs)
      unless aux c.name && xs.size == is.size + ys.size && xs.take is.size == is &&
        Meta.isMatcherCore env c.name == d.name.getString!.startsWith "match_" do return false
      let value (d : DefinitionVal) (e : Expr) := d.value.instantiateLevelParams d.levelParams e.constLevels!
      return ← inside ((value c f).beta is) (value d g) <&&> ((xs.drop is.size).zip ys).allM fun (x, y) => alike x y
  | _, _ => pure ()
  match a, b with
  | .app .., .app .. =>
    if a.getAppNumArgs != b.getAppNumArgs then return false
    alike f g <&&> (a.getAppArgs.zip b.getAppArgs).allM fun (x, y) => alike x y
  | .lam n t x i, .lam m u y j | .forallE n t x i, .forallE m u y j => pure (i == j && named n m) <&&> alike t u <&&> alike x y
  | .letE n t v x i, .letE m u w y j => pure (i == j && named n m) <&&> alike t u <&&> alike v w <&&> alike x y
  | .proj s i x, .proj t j y => pure (s == t && i == j) <&&> alike x y
  | .mdata i x, .mdata j y => pure (i == j) <&&> alike x y
  | _, _ => return a == b

/-- The items in the instance v, each with the field of the unknown instance x that stands for it. -/
partial def fieldsOf (v x : Expr) : M (List (Name × Expr)) := do
  let env ← get
  let some (.ctorInfo k) := env.find? v.getAppFn.constName | throw (.userError "not an instance")
  if ((← read).insts.lookup k.induct).isNone then throw (.userError s!"{k.induct} is not a CLASS")
  (getStructureFields env k.induct).toList.zip v.getAppArgs.toList |>.flatMapM fun (f, a) => do
    let field := mkApp (mkConst (k.induct ++ f)) x
    let n := a.eta.getAppFn.constName
    if env.find? n matches some (.ctorInfo _) then return ← fieldsOf a field
    unless ← alike a.eta (mkAppN (mkConst n) (← insts n)) do throw (.userError s!"field {f}")
    return [(n, field)]

/-- Aeneas takes a constant of another crate to have the type Result T. If it has the type T, it is read as ok of it. -/
def lifted (ci : ConstantInfo) (gen : Expr) : M Expr := do
  let .axiomInfo { type := .app (.const `Aeneas.Std.Result ls) _, .. } := ci | return gen
  let .ok t := Kernel.check (← get) {} gen | return gen
  return if t.isAppOf `Aeneas.Std.Result then gen else mkApp2 (mkConst `Aeneas.Std.Result.ok ls) t gen

/-- Aeneas's term, read in Gen. Auxiliary constants are copied under other names. -/
partial def inGen (e : Expr) : M Expr := do
  let env ← get
  let mut to : NameMap (Name × Array Expr) := {}
  let mut consts : NameMap Expr := {}
  for n in e.getUsedConstants do
    let some ci := (← read).raw[n]? | continue
    if let some f := (← read).fields.find? (home env n) then consts := consts.insert n f; continue
    unless aux n do
      let (h, args) := (home env n, ← insts (home env n))
      if (← read).closed.any (·.isPrefixOf h) then throw (.userError s!"uses {h}, which is not a field")
      to := to.insert n (h, args)
      if ci.levelParams.isEmpty then consts := consts.insert n (← lifted ci (mkAppN (mkConst h) args))
      continue
    let name := `_raw ++ (← read).crate ++ n
    to := to.insert n (name, #[])
    if (← get).contains name then continue
    let v := { ci.toConstantVal with name, type := ← inGen ci.type }
    match ci with
    | .defnInfo d => add (.defnDecl { d with toConstantVal := v, value := ← inGen d.value, all := [name] })
    | _ =>  -- a proof: only its statement matters
      add (.defnDecl { v with name := name ++ `statement, type := .sort 0, value := v.type, hints := .opaque, safety := .safe })
      add (.axiomDecl { v with isUnsafe := false })
  let rec go (e : Expr) := e.replace fun
    | .const n ls => consts.find? n <|> (to.find? n).map fun (m, args) => mkAppN (mkConst m ls) args
    | .proj s i b => some (.proj (home env s) i (go b))
    | _ => none
  return go e

/-- A comment of Aeneas, without the lines that translate.py leaves out. tools/second reads these comments. -/
def comment (s : String) : String := "comment" ++ String.join (((s.splitOn "\n").map (·.trimAscii.toString)).filter fun l =>
  !["Source: ", "Visibility: ", "Name pattern: "].any (l.startsWith ·))

/-- How far Lean unfolds a constant, and whether it is a projection, a structure, protected, a class, an instance or a structure that extends another.
Last, its comment. -/
def marksOf (env : Environment) (n : Name) : List String :=
  [(getReducibilityStatusCore env n).toAttrString].erase "[semireducible]" ++
    ([("projectionFnInfoExt", env.isProjectionFn n), ("structureExt", isStructure env n), ("protectedExt", isProtected env n),
      ("class", isClass env n), ("instance", Meta.isInstanceCore env n), ("extends", (getStructureInfo? env n).any (!·.parentInfo.isEmpty))].filter (·.2)).map (·.1) ++
    (docStringExt.find? env n).toList.map comment

/-- The same, from a compiled file of Aeneas, which has no classes, instances or extended structures. Each entry of these tables is or starts with the name of a constant. -/
unsafe def readMarks (d : ModuleData) (m : NameMap (List String)) : NameMap (List String) := Id.run do
  let mut m := m
  for k in ["reducibilityCore", "projectionFnInfoExt", "structureExt", "protectedExt", "docStringExt"] do
    for e in d.entries.flatMap fun (x, es) => if x.getString! == k then es else #[] do
      let n := if k == "protectedExt" then unsafeCast e else (unsafeCast e : Name × NonScalar).1
      let mark := if k == "reducibilityCore" then (unsafeCast e : Name × ReducibilityStatus).2.toAttrString
        else if k == "docStringExt" then comment (unsafeCast e : Name × String).2 else k
      m := m.insert n (m.getD n [] ++ [mark].erase "[semireducible]")
  return m

/-- The tables of Lean in which a file of Gen may have entries. The others hold default instances, coercions, notation and the like. -/
def tables := "declRangeExt docStringExt moduleDocExt namespacesExt modPkgExt extraModUses deprecatedModuleExt exportedAxiomsExt
  reducibilityCore projectionFnInfoExt structureExt classExtension instanceExtension Meta.Match.Extension.extension auxRecExt noConfusionExt
  sparseCasesOnExt protectedExt deprecatedAttr completionBlackListExt elabAsElim backwardDefeqAttr congrKindsExt simpExtension grindExt
  symbolFrequency sineQueNon globalSimpExt rust_loop rust_loop_body inlineAttrs declMapExt Compiler.LCNF".split Char.isWhitespace |>.toStringList |>.filter (· != "")

def same (layers : List (Name × String × List (Name × Expr))) (ci : ConstantInfo) : M Unit := do
  let env ← get
  let n := home env ci.name
  let on := layers.filter fun (_, pre, _) => !(pre.splitOn ",").any (n.toString.startsWith ·)
  withReader (fun x => { x with crate := on.foldl (· ++ ·.1) x.crate, fields := .ofList (on.flatMap (·.2.2)) _,
                                closed := on.map (·.2.1.splitOn "," |>.head!.toName) }) do
  let (ls, is) := (ci.levelParams.map .param, ← insts n)
  unless (is.flatMap (·.getUsedConstants.filter (·.getRoot == `_some))).toList.Nodup do throw (.userError "two instances of a class")
  let gen ← lifted ci (mkAppN (mkConst n ls) is)
  let type ← inGen ci.type
  let name := (← read).crate ++ n
  let check (k : Name) (value : Expr) := add <| .defnDecl
    { name := k ++ name, levelParams := ci.levelParams, type, value, hints := .opaque, safety := .safe }
  check `_type gen
  unless ci matches .axiomInfo _ do
    unless ← alike (typeAt (env.find? n).get! ls is) type do throw (.userError "another text of the type")
    let own (marks : List String) := marks.filter fun s => n == ci.name || !s.startsWith "comment"
    unless own (marksOf env n) == own ((← read).marks.getD ci.name []) do throw (.userError "other attributes or comment")
  match ci, (← get).find? n with
  | .defnInfo d, some (.defnInfo g) =>
    let v ← inGen d.value
    check `_value v
    unless d.safety == .safe && g.safety == .safe && Kernel.isDefEqGuarded (← get) {} gen v do throw (.userError "another value")
    unless ← alike ((g.value.instantiateLevelParams g.levelParams ls).beta is) v do throw (.userError "another text")
    unless is.all fun i => i.occurs v || i.occurs type do throw (.userError "an instance that it does not use")
  | .inductInfo d, some (.inductInfo g) =>
    unless d.ctors.map (home env) == g.ctors do throw (.userError "other constructors")
    let fields ← d.ctors.mapM fun k => return (← inGen (← read).raw[k]!.type).replace fun e => if e.isAppOf n then some (.sort 0) else none
    unless is.all fun i => fields.any i.occurs do throw (.userError "an instance that it does not use")
  | .ctorInfo _, some (.ctorInfo _) | .recInfo _, some (.recInfo _) | .axiomInfo _, some (.defnInfo _ ) | .axiomInfo _, some (.inductInfo _) => pure ()
  | _, _ => throw (.userError "another kind of constant")

/-- The constants that e mentions, looking through auxiliary ones. -/
partial def uses (e : Expr) : M (Array Name) := do
  let mut r := #[]
  for n in e.getUsedConstants do
    match (← read).raw[n]? with
    | some (.defnInfo d) => r := r ++ (← if aux n then uses d.value else pure #[n])
    | _ => r := r.push n
  return r

partial def binders (ci : ConstantInfo) : M NameSet := do
  let found ← IO.mkRef ({} : NameSet)
  for e in ci.type :: ci.value?.toList do
    e.forEach (m := IO) fun
      | .lam n .. | .forallE n .. | .letE n .. => found.modify (·.insert n)
      | _ => pure ()
    for n in e.getUsedConstants do
      let some c := (← read).raw[n]? | continue
      if aux n && c matches .defnInfo _ then found.modify (· ++ (← binders c))
  if let .inductInfo i := ci then
    for k in i.ctors do found.modify (· ++ (← binders (← read).raw[k]!))
  found.get

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let [dirs, mods, is] := args.splitOn "--" | return 2
  let is := is.map (·.splitOn "=")
  let pre := is.map (·[2]?.getD "")
  let is := is.map fun p => (p[0]!.toName, p[1]!.toName)
  enableInitializersExecution
  let env ← importModules (mods.toArray.map fun m => { module := m.toName }) {} (loadExts := true)
  if env.constants.toList.any fun (n, _) => [`_raw, `_type, `_value, `_some].contains n.getRoot then return 1
  let st ← IO.mkRef env
  let layers ← (is.zip pre).filterMapM (m := M) (fun ((c, i), pre) => do
    let some (.defnInfo d) := env.find? i | return none
    if env.isProjectionFn i then return none
    add (.axiomDecl { name := `_some ++ c, levelParams := [], type := mkConst c, isUnsafe := false })
    let fields ← fieldsOf (d.value.beta (← insts i)) (mkConst (`_some ++ c))
    for (n, field) in fields do
      let item := (typeAt (env.find? n).get! [] (← insts n)).replace fun e => fields.lookup e.constName
      let item := if let .forallE `self t b i := item then .forallE `h t b i else item
      unless ← alike (typeAt (env.find? field.appFn!.constName).get! [] #[field.appArg!]) item do throw (.userError s!"the type of {field}")
    return some (c, pre, fields)) |>.run { raw := {}, insts := is, crate := `_ } st
  let mut (bad, count) := (0, 0)
  let mut defined : NameSet := {}
  let mut external : NameSet := {}
  for (d, i) in dirs.zipIdx do
    let mut raw : Std.HashMap Name ConstantInfo := {}
    let mut marks := {}
    for o in ← System.FilePath.readDir d do
      if o.path.extension == "olean" then
        let data := (← readModuleData o.path).1
        marks := readMarks data marks
        for ci in data.constants do raw := raw.insert ci.name ci
    let ctx := { raw, marks, insts := is, crate := .num .anonymous i }
    let out ← IO.FS.Handle.mk (d ++ "/uses") .write
    let names ← IO.FS.Handle.mk (d ++ "/binders") .write
    for (n, ci) in raw do
      if aux n || ci matches .thmInfo _ then continue
      count := count + 1
      if ci matches .axiomInfo _ then external := external.insert n else defined := defined.insert (home env n)
      if let .defnInfo v := ci then out.putStrLn s!"{n} {" ".intercalate ((← (uses v.value).run ctx st).toList.map toString)}"
      names.putStrLn s!"{n} {" ".intercalate ((← (binders ci).run ctx st).toList.filter (·.isAtomic) |>.map toString)}"
      try (same layers ci).run ctx st catch e => bad := bad + 1; IO.println s!"{n}: {e}"
  let model (n : Name) := (env.getModuleIdxFor? n).any fun i => (`Sylvanite.TCB.Model).isPrefixOf env.header.moduleNames[i]!
  for n in external.toList do
    unless defined.contains n || model n && (`sylvanite_ct).isPrefixOf n do bad := bad + 1; IO.println s!"{n}: no model"
  for (c, pre, fields) in layers do
    unless (fields.map (·.1)).Nodup do bad := bad + 1; IO.println s!"{c}: two fields for one item"
    for (n, _) in fields do
      unless defined.contains n && (pre.splitOn ",")[0]!.toName.isPrefixOf n do bad := bad + 1; IO.println s!"{n}: a field that is not an item of its layer"
  -- Aeneas's attribute discriminant adds an instance.
  let discriminant (ci : ConstantInfo) :=
    let body := (ci.value?.getD default).getLambdaBody
    let reader := (body.getArgD 0 default).getAppFn.constName ++ `read_discriminant
    aux ci.name && Meta.isInstanceCore env ci.name && ci.name.isAtomic && body.isAppOfArity `Aeneas.Std.Discriminant.mk 3 && body.appArg!.isAppOf reader && defined.contains reader
  -- What Lean adds has no position in the source. A term can make Lean add other definitions than these, with any value.
  let ofType (n : Name) := env.find? n.getPrefix matches some (.inductInfo _) | some (.ctorInfo _)
  let added (ci : ConstantInfo) :=
    let s := if let .str _ s := ci.name then s else ""
    (declRangeExt.find? env ci.name).isNone && (ci matches .thmInfo _ || !aux ci.name || Meta.isMatcherCore env ci.name || s == "splitter" ||
      s.startsWith "_sparseCasesOn_" || ofType ci.name && ["_sizeOf_", "_flat_ctor", "noConfusion"].any (s.startsWith ·))
  for (m, data) in env.header.moduleNames.zip env.header.moduleData do
    unless m.getRoot == `Sylvanite do continue
    let gen := (`Sylvanite.Gen).isPrefixOf m
    let all := data.imports.map (·.module)
    unless all.contains `Aeneas && all.all fun i => [`Init, `Aeneas].contains i || gen && mods.contains i.toString do
      bad := bad + 1; IO.println s!"{m}: imports"
    for (x, es) in data.entries do
      let name := (privateToUserName x).toString ++ "."
      unless es.isEmpty || (tables ++ if gen then [] else ["stepMap", "specMap"]).any fun t => s!".{name}".contains s!".{t}." do bad := bad + 1; IO.println s!"{m}: entries in {x}"
      -- An empty namespace can hide another one from `open`.
      for e in if x.getString! == "namespacesExt" then es else #[] do
        unless data.constNames.any (unsafeCast e : Name).isPrefixOf || (unsafeCast e : Name).isAtomic && (unsafeCast e : Name).toString.startsWith "sylvanite_" do
          bad := bad + 1; IO.println s!"{m}: the namespace {(unsafeCast e : Name)}"
      for e in if x == Meta.instanceExtension.ext.name then es else #[] do
        let ok : Bool := match (unsafeCast e : ScopedEnvExtension.Entry Meta.InstanceEntry) with
          | .scoped ns i => ns == `sylvanite_core.Shipped && i.globalName?.any (·.getPrefix == ns)
          | .global i => i.globalName?.any fun n => data.constants.any fun c =>
            c.name == n && (discriminant c || added c && n.getString! == "_sizeOf_inst" || env.isProjectionFn n && is.any (·.2 == n))
        unless ok do bad := bad + 1; IO.println s!"{m}: another instance"
    -- tools/second leaves out the files of the classes and instances.
    let glue := m == `Sylvanite.Gen.Shipped || is.any fun (c, _) => m == `Sylvanite.Gen.T ++ c.getString!.toName
    for ci in data.constants do
      unless gen do
        unless (privateToUserName ci.name).getRoot == `sylvanite_ct do bad := bad + 1; IO.println s!"{ci.name} ({m}): not a model"
        continue
      if glue && defined.contains ci.name then bad := bad + 1; IO.println s!"{ci.name}: an item in {m}"
      for n in ci.getUsedConstantsAsSet.toList do
        if model n && !external.contains n then bad := bad + 1; IO.println s!"{ci.name}: Aeneas does not mention {n}"
      if let .defnInfo { name := .str `sylvanite_core.Shipped _, type := .const c [], value, .. } := ci then
        let i := (is.lookup c).getD .anonymous
        let value := value.replace fun e => if (`sylvanite_core.Shipped).isPrefixOf e.constName then (env.find? e.constName).bind (·.value?) else none
        unless value == mkAppN (mkConst i) (← (insts i true).run { raw := {}, insts := is, crate := `_ } st) do
          bad := bad + 1; IO.println s!"{ci.name}: not the instance that ships"
        continue
      let layer := is.any fun (c, i) => env.contains i && (c.isPrefixOf ci.name && added ci || !isProtected env ci.name &&
        ([c, i].contains ci.name || c.isPrefixOf ci.name && (env.isProjectionFn ci.name || ci matches .ctorInfo _)))
      unless defined.contains ci.name || (aux ci.name || ci matches .thmInfo _) && added ci || discriminant ci || layer do
        bad := bad + 1; IO.println s!"{ci.name} ({m}): not written by Aeneas"
  IO.println s!"raw: {count} constants compared, {bad} faults"
  return if bad == 0 && count > 0 then 0 else 1
