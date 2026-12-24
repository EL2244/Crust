import Lean
/-! # Audit of compiled modules

Run by check.py as: lean --run Audit.lean JOB, where the file JOB has one item a line:
  root NAME            a top folder of this development
  load MODULE          a module to load
  top THEOREM MODULE   a theorem that must exist in that module
  allow NAME           a definition, premise or module that allowed.txt lists
  build PATH           the folders that hold our object files
  source PATH          the folders that hold our sources
  open MODULE NAME...  the words after each open of a module
  whole MODULE NAME... the namespaces that a module opens whole
  named MODULE NAME... the names that a module opens one by one, in pairs of a namespace and a name
  tactic MODULE        a module that uses a tactic of this development
The program loads object files, with all of Mathlib beside them, and takes them as Lean wrote them: a forged file can mislead it. Its rules are lists of known forms. It prints one line for each top theorem, for each closed
proposition that we define and for each problem, and a last line that begins with DONE. -/
open Lean Meta

def libraries : List Name := [`Init, `Std, `Lean, `Lake, `Mathlib, `Batteries, `Aesop, `Qq, `ProofWidgets, `ImportGraph,
  `LeanSearchClient, `Plausible, `Cli, `Aeneas, `AeneasMeta]
/-- Tables of an object file that change how later files are parsed or elaborated, or that run code at import. -/
def barredTables : List Name := [`Lean.regularInitAttr, `Lean.builtinInitAttr, `Lean.Parser.parserExtension, `Lean.Elab.macroAttribute,
  `Lean.Elab.Term.termElabAttribute, `Lean.Elab.Command.commandElabAttribute, `Lean.Elab.Tactic.tacticElabAttribute,
  `Lean.Meta.unificationHintExtension, `Lean.Meta.Simp.simprocDeclExt, `Lean.PrettyPrinter.Delaborator.delabAttribute,
  `Lean.PrettyPrinter.Delaborator.appUnexpanderAttribute, `Lean.Meta.customEliminatorExt]
def symbolTables : List Name := [`Lean.Parser.parserExtension, `Lean.Elab.macroAttribute, `Lean.PrettyPrinter.Delaborator.appUnexpanderAttribute]
def notationTypes : List Name := [``ParserDescr, ``TrailingParserDescr, ``Macro, ``PrettyPrinter.Unexpander]
def metaTypes : List Name := [``Parser.Parser, ``Elab.Command.CommandElab, ``Elab.Command.CommandElabM, ``Elab.Term.TermElab,
  ``Elab.Term.TermElabM, ``Elab.Tactic.Tactic, ``Elab.Tactic.TacticM, ``MetaM, ``CoreM, ``Environment]
/-- Tables that instance search and unfolding read. The audit loads these alone, and no initializer. -/
def neededTables : List Name := [`Lean.Meta.instanceExtension, `Lean.classExtension, `reducibilityCore, `reducibilityExtra,
  `Lean.reducibilityCoreExt, `Lean.reducibilityExtraExt, `Lean.Meta.Match.Extension.extension, `Lean.Meta.unificationHintExtension,
  `Lean.Meta.defaultInstanceExtension]

def loadTables (env : Environment) : IO Environment := do
  let mut env := env
  for ext in ← persistentEnvExtensionsRef.get do
    if neededTables.contains ext.name || [`Lean.structureExt, `Lean.namespacesExt].contains (privateToUserName ext.name) then
      let entries := (ext.toEnvExtension.getState (asyncMode := .sync) env).importedEntries
      let state ← ext.addImportedFn entries { env, opts := {} }
      env := ext.modifyState (asyncMode := .sync) env fun _ => state
  return env

def moduleOf (env : Environment) (c : Name) : Name :=
  (env.getModuleIdxFor? c).map (env.header.modules[·.toNat]!.module) |>.getD .anonymous

/-- The module m imports the module n, or is it. -/
def imports (env : Environment) (m n : Name) : Bool := Id.run do
  let mut seen : NameSet := {}
  let mut stack := #[m]
  while !stack.isEmpty do
    let x := stack.back!
    stack := stack.pop
    if x == n then return true
    if seen.contains x then continue
    seen := seen.insert x
    if let some k := env.getModuleIdx? x then stack := stack ++ env.header.moduleData[k.toNat]!.imports.map (·.module)
  return false

/-- Inductive types, their constructors and their recursors count as one node, named by the first type of the block. -/
def node (env : Environment) (c : Name) : Name := match env.find? c with
  | some (.inductInfo v) => v.all.head!
  | some (.recInfo v) => v.all.head!
  | some (.ctorInfo v) => match env.find? v.induct with | some (.inductInfo i) => i.all.head! | _ => c
  | _ => c
def uses (env : Environment) (c : Name) : Array Name :=
  let raw := match env.find? c with
    | some (.inductInfo v) => v.all.foldl (init := #[]) fun acc i => match env.find? i with
      | some (.inductInfo w) => w.ctors.foldl (init := acc ++ w.type.getUsedConstants) fun acc k =>
          acc ++ ((env.find? k).map fun (ci : ConstantInfo) => ci.type.getUsedConstants).getD #[k]
      | _ => acc.push i
    | some (.defnInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
    | some (.thmInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
    | some (.opaqueInfo v) => v.type.getUsedConstants ++ v.value.getUsedConstants
    | some v => v.type.getUsedConstants
    | none => #[]
  (raw.map (node env)).filter (· != c)

def isProofConst (c : Name) : MetaM Bool := do
  match (← getEnv).find? c with
  | some (.thmInfo _) => return true
  | some (.defnInfo v) => isProp v.type
  | some (.opaqueInfo v) => isProp v.type
  | _ => return false
/-- Our definitions that a statement reads: the walk follows types, bodies and constructors, and stops at proofs. -/
def reads (ours : Name → Bool) (type : Expr) : MetaM (Array Name) := do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut out := #[]
  let mut stack := type.getUsedConstants
  while !stack.isEmpty do
    let c := stack.back!
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    if !ours c || (← isProofConst c) then continue
    out := out.push c
    stack := (stack ++ uses env (node env c)).push (node env c)
  return out

/-- The statement is True once our definitions at its head are unfolded, under any binders. -/
partial def saysNothing (ours : Name → Bool) (type : Expr) : MetaM Bool :=
  forallTelescope type.headBeta fun xs body => do
    if body.isConstOf ``True then return true
    if !xs.isEmpty then return ← saysNothing ours body
    let some (.defnInfo v) := body.getAppFn.constName?.bind (← getEnv).find? | return false
    if !ours v.name then return false
    saysNothing ours ((v.value.instantiateLevelParams v.levelParams body.getAppFn.constLevels!).beta body.getAppArgs)

/-- The class that a type ends in, through reducible definitions. -/
partial def classOf (env : Environment) (type : Expr) : Option Name := do
  let k ← type.getForallBody.consumeMData.getAppFn.constName?
  if isClass env k then return k
  let .defnInfo v ← env.find? k | none
  if getReducibilityStatusCore env k matches .reducible then classOf env v.value.getLambdaBody else none
/-- The arguments by which a search picks an instance of the class: those that are neither results nor instances. -/
def inputs (cls : Expr) : MetaM (Array Expr) := do
  let results := (getOutParamPositions? (← getEnv) cls.getAppFn.constName!).getD #[]
  let info := (← getFunInfo cls.getAppFn).paramInfo
  (cls.getAppArgs.zipIdx.filter fun (_, i) => !results.contains i && !info[i]?.any (·.binderInfo.isInstImplicit)).mapM fun (a, _) => whnfI a
/-- Equal by unfolding, or one constant on arguments that are equal or are instances of a class with one value. -/
partial def alike (a b : Expr) : MetaM Bool := do
  if ← withTransparency .all (isDefEq a b) then return true
  if !a.isApp || a.getAppFn != b.getAppFn || a.getAppNumArgs != b.getAppNumArgs then return false
  (a.getAppArgs.zip b.getAppArgs).allM fun (x, y) => do
    alike x y <||> forallTelescopeReducing (← inferType x) fun _ t => return (← isClass? t).isSome && (← synthInstance? (← mkAppM ``Subsingleton #[t])).isSome
/-- For a term whose type is a class of the libraries: none if a search finds no instance there, and otherwise whether the one found
has another type or value. The search leaves the results of the class open and finds its instance arguments anew. -/
def differs (ours : Name → Bool) (e : Expr) : MetaM (Option Bool) := do
  let cls ← whnfR (← inferType e)
  let some k := cls.getAppFn.constName? | return some false
  if ours k || !isClass (← getEnv) k || (← isProp cls) then return some false
  try
    if (← synthInstance? (← mkAppM ``Subsingleton #[cls])).isSome then return some false
    let results := (getOutParamPositions? (← getEnv) k).getD #[]
    let (xs, kinds, _) ← forallMetaTelescopeReducing (← inferType cls.getAppFn)
    let fits ← cls.getAppArgs.zipIdx.allM fun (a, i) => do
      if results.contains i then return true
      let found ← if kinds[i]!.isInstImplicit then try synthInstance? (← instantiateMVars (← inferType xs[i]!)) catch _ => pure none else pure none
      isDefEq xs[i]! (found.getD a)
    let some theirs ← synthInstance? (← if fits then instantiateMVars (mkAppN cls.getAppFn xs) else pure cls) | return none
    if !(← withTransparency .all (isDefEq (← inferType theirs) cls)) then return some true
    if ← alike (← instantiateMVars theirs) e then return some false
    -- on a type whose library σ-algebra is discrete, the σ-algebra of all sets is the same value
    if k == `MeasurableSpace then
      if (← synthInstance? (← mkAppOptM `DiscreteMeasurableSpace #[cls.appArg!, theirs])).isSome then
        if ← withTransparency .all (isDefEq e (← mkAppOptM `Top.top #[cls, none])) then return some false
    return some true
  catch _ => return some true  -- a comparison that cannot be made counts as a difference
/-- The same for a definition at its own variables. -/
def overrides (ours : Name → Bool) (c : Name) : MetaM (Option Bool) := do
  let some (.defnInfo v) := (← getEnv).find? c | return some false
  if (classOf (← getEnv) v.type).isNone then return some false
  forallTelescopeReducing v.type fun xs cls => do
    let r ← differs ours (mkAppN (.const c (v.levelParams.map .param)) xs)
    -- no use meets an instance of a library if the class is taken at a type of ours
    let settled := (← inputs (← whnfR cls)).any (·.getLambdaBody.getAppFn.constName?.any ours)
    return if settled then some (r.getD false) else r
/-- An instance that gives a class of the libraries to types that name nothing of ours can make a standard symbol take another type. -/
def foreignInstance (ours : Name → Bool) (type : Expr) : MetaM Bool :=
  forallTelescopeReducing type fun _ cls => do
    let cls ← whnfR cls
    if cls.isAppOf ``Inhabited then return false
    return !(← inputs cls).any fun a => (a.find? fun | .const n _ | .proj n .. => ours n && !n.isInternalDetail | _ => false).isSome
/-- An instance that a library gives too, with another value, once our definitions in the class, but for types and instances, are unfolded. -/
def overridesUnfolded (ours : Name → Bool) (c : Name) : MetaM Bool := tryCatchRuntimeEx (handler := fun _ => return true) do
  let some (.defnInfo v) := (← getEnv).find? c | return false
  forallTelescopeReducing v.type fun xs cls => do
    let env ← getEnv
    let cls ← whnfR cls
    let plain ← deltaExpand cls fun n => ours n && (env.find? n).any fun d => d matches .defnInfo _ && !d.type.getForallBody.isSort && (classOf env d.type).isNone
    let mine (a : Expr) := match a.getLambdaBody.getAppFn with | .const n _ | .proj n .. => ours n | _ => false
    if plain == cls || (← isProp cls) || (← inputs cls).any mine then return false
    try
      let some theirs ← synthInstance? plain | return false
      if (← synthInstance? (← mkAppM ``Subsingleton #[plain])).isSome then return false
      return !(← alike theirs (mkAppN (.const c (v.levelParams.map .param)) xs))
    catch _ => return true
/-- An instance that meets none of the libraries at its own variables may meet one where it is used, alone or under an instance of a library. -/
def overridesIn (ours : Name → Bool) (open_ : NameSet) (e : Expr) : MetaM (Option Name) := do
  let found ← IO.mkRef none
  forEachExpr e fun x => do
    let some c := x.getAppFn.constName? | return
    let under := !ours c && (((← getEnv).find? c).bind (classOf (← getEnv) ·.type)).isSome && x.getUsedConstants.any open_.contains
    if x.isApp && (open_.contains c || under) && (← differs ours x) == some true then found.set (some c)
  found.get
/-- The closed instances of the libraries in a term. Each must be the one that a search finds, since a file can change their ranks for itself. -/
def closedInstances (env : Environment) (ours : Name → Bool) (e : Expr) : IO (Array Expr) := do
  let found ← IO.mkRef #[]
  e.forEach' fun x => do
    let some c := x.getAppFn.constName? | return true
    if !x.hasLooseBVars && !ours c && ((env.find? c).bind (classOf env ·.type)).any (![``Decidable, `Fintype].contains ·) then found.modify (·.push x)
    return true
  found.get

def coercions : List Name := [``Coe, ``CoeTC, ``CoeOut, ``CoeOTC, ``CoeHead, ``CoeHTC, ``CoeTail, ``CoeHTCT, ``CoeDep, ``CoeT, ``CoeFun, ``CoeSort]
/-- A coercion leaves no name in a statement, so ours must start or end at a type of ours, or lead from proofs to proofs. Lean chains them
in the order CoeHead, CoeOut, Coe, CoeTail. So no chain passes through a type of ours if it is entered late and left early in that order. -/
def foreignCoercion (ours : Name → Bool) (type : Expr) : MetaM Bool :=
  forallTelescopeReducing type fun _ cls => do
    let cls ← whnfR cls
    let some k := cls.getAppFn.constName? | return false
    if !coercions.contains k then return false
    let ends := if k == ``CoeFun || k == ``CoeSort then [cls.getArg! 0] else [cls.getArg! 0, cls.appArg!]
    if ← ends.allM (isProp ·) then return false
    let mine ← ends.mapM fun a => return (← whnfI a).getAppFn.constName?.any ours
    return match mine with
      | [false, true] => ![``Coe, ``CoeTail, ``CoeDep, ``CoeT].contains k
      | [true, false] => ![``CoeHead, ``CoeOut, ``CoeDep, ``CoeT].contains k
      | _ => !mine.contains true

def suffixes (c : Name) : List Name :=
  let parts := c.components
  (List.range parts.length).tail.map fun k => (parts.drop k).foldl (· ++ ·) .anonymous
/-- The type of a constant, with the arguments that a use need not show left open. -/
partial def opened (type : Expr) : MetaM Expr := do
  match type with
  | .forallE n d b i =>
    if i.isExplicit && !d.isOptParam && !d.isAutoParam then withLocalDeclD n d fun x => do mkForallFVars #[x] (← opened (b.instantiate1 x))
    else opened (b.instantiate1 (← mkFreshExprMVar d.cleanupAnnotations))
  | _ => return type
/-- Ours can stand where theirs is read: argument by argument and in the result, the types agree or a coercion joins them. -/
partial def fits (ours theirs : Expr) : MetaM Bool := do
  let coerces (x type : Expr) : MetaM (Option Expr) := do return (← coerceSimple? x type).toOption
  if ← isDefEq ours theirs then return true
  match ← whnfR ours, ← whnfR theirs with
  | .forallE _ d b _, .forallE n e f _ => withLocalDeclD n e fun x => do
    let some y ← if ← isDefEq d e then pure (some x) else coerces x d | return false
    fits (b.instantiate1 y) (f.instantiate1 x)
  | .forallE .., _ | _, .forallE .. => return false
  | .sort u, .sort v => return u.isNeverZero && v.isNeverZero && !(← instantiateLevelMVars v).hasMVar
  | a, b => withLocalDeclD `x a fun x => return a.isProp && b.isConstOf ``Bool || (← coerces x b).isSome
def leading : Expr → Nat
  | .forallE _ _ b i => if i.isExplicit then 0 else leading b + 1
  | _ => 0
/-- The same for two constants. The instances that theirs asks for must exist at the types that the two share. -/
def fit (ours : Name → Bool) (c s : Name) : MetaM Bool := tryCatchRuntimeEx (handler := fun _ => return true) do
  let whole ← inferType (← mkConstWithFreshMVarLevels s)
  let (xs, kinds, body) ← forallMetaBoundedTelescope whole (leading whole)
  let theirs ← opened body
  if theirs.isMVar || !(← fits (← opened (← inferType (← mkConstWithFreshMVarLevels c))) theirs) then return false
  (xs.zip kinds).allM fun (x, k) => do
    let type ← instantiateMVars (← inferType x)
    if !k.isInstImplicit then return true
    if type.hasExprMVar then return !type.getUsedConstants.any ours else return (← synthInstance? type).isSome
/-- A definition that stands in a source file, and that Lean did not derive. -/
def written (env : Environment) (c : Name) : Bool :=
  let place (c : Name) := (declRangeExt.find? env c <|> declRangeExt.find? (level := .server) env c).map (·.range.pos)
  !env.find? c matches some (.thmInfo _) && (place c).isSome && place c != place c.getPrefix
/-- The name with Latin letters in place of some letters that look like them. Names of one letter stay. -/
def latin : Name → Name
  | .str p s => .str (latin p) (if s.length < 2 then s else s.map fun x => (("αγεηικνρτυχωϰϱℯℊℴℓ".toList.zip "ayenikvptuxwkpegol".toList).lookup x).getD x)
  | n => n
/-- A hash of a term that reads numbers and names whole. -/
partial def digest (e : Expr) : StateM (Std.HashMap Expr UInt64) UInt64 := do
  if let some h := (← get)[e]? then return h
  let h ← match e with
    | .app f a => pure (mixHash 1 (mixHash (← digest f) (← digest a)))
    | .lam _ d b _ => pure (mixHash 2 (mixHash (← digest d) (← digest b)))
    | .forallE _ d b _ => pure (mixHash 3 (mixHash (← digest d) (← digest b)))
    | .letE _ d v b _ => pure (mixHash (← digest d) (mixHash (← digest v) (← digest b)))
    | .mdata _ b => digest b
    | .proj n i b => pure (mixHash (hash s!"{n} {i}") (← digest b))
    | .const n ls => pure (hash s!"{n} {ls}")
    | e => pure (hash (toString e))
  modify (·.insert e h); return h
def prefixes : Name → List Name
  | n@(.str p _) => n :: prefixes p
  | .num p _ => prefixes p
  | .anonymous => [.anonymous]
/-- A constant that a reader could take this one for: a name of ours or of one of our aliases, with some first parts removed, is
its name or alias. A dotted name of a library counts at any type, unless ours is a member of a type of ours into which no coercion leads. Else the two must fit.
Among our own names, a dotted one counts that a proof file takes from another file. -/
def shadows (ours : Name → Bool) (theirs : NameMap Name) (aliases : List Name) (c : Name) (entered : NameSet := {}) : MetaM (Option Name) := do
  let env ← getEnv
  let proof (n : Name) := (moduleOf env n).components.contains `Proof
  let names := (if ours c then [privateToUserName c] else []) ++ aliases
  let names := names ++ (names.map latin).filter (!names.contains ·)
  let member ← pure (ours c.getPrefix && !entered.contains c.getPrefix) <&&> (return (← whnfR (env.find? c.getPrefix).get!.type.getForallBody).isSort)
  (names ++ names.flatMap suffixes).findSomeM? fun s => do
    let x := if env.contains s then s else theirs.getD s .anonymous
    if !env.contains x || x == c then return none
    if ours x && (s.isAtomic || !written env x || !proof c || proof x) then return none
    return if !ours x && !s.isAtomic && !member || (← fit ours c x) then some x else none
/-- Lean prefers a name of the namespace at hand to a name that a file opens. This finds an opened constant that c hides from the user u:
one of a library, or, for a claim in the line of a theorem, one of ours that lies deeper in the namespace of c. A file can open a namespace,
or single names of it, through another that it opens whole, which is followed for two steps. There a renaming is not followed. -/
def hides (ours : Name → Bool) (theirs : NameMap Name) (opens whole : List Name) (named : List (Name × Name)) (aliases : List Name) (u c : Name) : MetaM (Option Name) := do
  let env ← getEnv
  let spaces := prefixes (privateToUserName u).getPrefix
  let spelled := (privateToUserName c :: aliases).flatMap fun a => spaces.filterMap fun p => if p != a && p.isPrefixOf a then some (a.replacePrefix p .anonymous) else none
  let through (ns : List Name) := (ns.flatMap fun n => whole.map (n ++ ·)).filter env.isNamespace
  let first := through spaces
  let second := through first
  let wide := (opens.flatMap fun o => spaces.map (· ++ o)) ++ second ++ through second
  let single (s : Name) := (named.filter (·.2.isPrefixOf s)).flatMap fun x => (first ++ second).map (· ++ x.1 ++ s)
  (spelled.flatMap fun s => (wide.map (· ++ s) ++ single s).map (s, ·)).findSomeM? fun (s, y) => do
    let x := if env.contains y then y else theirs.getD y .anonymous
    if !env.contains x || x == c || s.isAtomic && isProtected env x then return none
    if ours x && !(written env x && (env.find? u).any (·.isTheorem) && (env.find? c).any (·.type.isProp) && c.getPrefix.isPrefixOf x.getPrefix) then return none
    return if ← fit ours c x then some x else none

/-- The constants that a proposition is a conjunction of. One at special universes does not count. -/
partial def conjuncts (type : Expr) : List Name :=
  match type.consumeMData.and?, type.consumeMData with
  | some (a, b), _ => conjuncts a ++ conjuncts b
  | _, .const c ls => if ls.all (·.isParam) && ls.eraseDups.length == ls.length then [c] else []
  | _, _ => []

/-- For a theorem that gives a claim from other claims and from instances that exist: the claims that it needs. -/
partial def premisesOf (type : Expr) : MetaM (Option (List Name)) := do
  let .forallE _ d b i := type | return some []
  if d.hasLooseBVars || b.hasLooseBVars then return none
  let some rest ← premisesOf b | return none
  if !i.isInstImplicit then return d.consumeMData.constName?.map (· :: rest)
  let weaker := if d.isAppOfArity `Fintype 1 then some `Finite else if d.isAppOfArity ``Inhabited 1 then some ``Nonempty else none
  try
    if d.isAppOf ``DecidableEq || d.isAppOf ``Decidable || (← synthInstance? d).isSome then return some rest
    let some k := weaker | return none
    return if (← synthInstance? (← mkAppM k #[d.appArg!])).isSome then some rest else none
  catch _ => return none

/-- The source of a declaration, from its first mark or from the end of its name, or the lines before it. -/
def sourceOf (folders : List String) (env : Environment) (c : Name) (whole : Bool) (before := false) : IO String := do
  let some r := declRangeExt.find? env c | return ""
  let p := if whole then r.range.pos else r.selectionRange.endPos
  for d in folders do
    let path : System.FilePath := s!"{d}/{(toString (moduleOf env c)).replace "." "/"}.lean"
    if ← path.pathExists then
      if before then return "\n".intercalate ((← IO.FS.lines path).extract 0 p.line).toList
      let lines := ((← IO.FS.lines path).extract (p.line - 1) r.range.endPos.line).toList
      return String.ofList (("\n".intercalate lines).toList.drop p.column)
  return ""
/-- The binders that a text shows before its colon (the name, and whether the bracket is square), and the text after the colon. -/
partial def shown (text : List Char) (acc : Array (Option String × Bool) := #[]) : Array (Option String × Bool) × List Char :=
  let opens (c : Char) := "([{⦃⟨".toList.contains c
  let rec group (cs : List Char) (depth : Nat) (inside : List Char) : List Char × List Char := match cs with
    | [] => (inside.reverse, [])
    | c :: r => if ")]}⦄⟩".toList.contains c then (if depth == 1 then (inside.reverse, r) else group r (depth - 1) (c :: inside))
      else group r (if opens c then depth + 1 else depth) (c :: inside)
  let name (w : String) := if w == "_" then none else some ((w.replace "«" "").replace "»" "")
  match text.dropWhile Char.isWhitespace with
  | '.' :: '{' :: r => shown (group r 1 []).2 acc
  | '-' :: '-' :: r => shown (r.dropWhile (· != '\n')) acc
  | ':' :: r => (acc, r)
  | [] => (acc, [])
  | c :: r =>
    if opens c then
      let (inside, rest) := group r 1 []
      let head := inside.takeWhile (· != ':')
      let words := ((String.ofList head).split Char.isWhitespace).toList.map (·.copy) |>.filter (· != "")
      if c == '[' then shown rest (acc.push (if head.length < inside.length && words.length == 1 then words.head? else none, true))
      else shown rest (acc ++ words.map fun w => (name w, false))
    else
      let w := c :: r.takeWhile fun x => !x.isWhitespace && x != ':' && !opens x
      shown (r.drop (w.length - 1)) (acc.push (name (String.ofList w), false))
/-- How many first binders of a theorem come from variables: its text fits the later ones alone. In doubt the count is the larger one. -/
def unshown (type : Expr) (text : String) : Nat := Id.run do
  let rec binders : Expr → List (Name × BinderInfo)
    | .forallE n _ b i => (n, i) :: binders b
    | .mdata _ b => binders b
    | _ => []
  let bs := (binders type).toArray
  let (own, rest) := shown text.toList
  let rest := rest.dropWhile fun c => c.isWhitespace || c == '('
  let own := if own.isEmpty && rest.head? == some '∀' then (shown ((rest.drop 1).takeWhile (· != ','))).1.extract 0 1 else own
  if own.isEmpty then return (bs.findIdx? fun (n, i) => n.hasMacroScopes && i.isExplicit).getD bs.size
  let fits (k : Nat) := k + own.size ≤ bs.size && (own.zip (bs.extract k bs.size)).all fun ((w, square), n, i) =>
    square == i.isInstImplicit && w.all (· == n.eraseMacroScopes.toString (escape := false))
  return ((List.range (bs.size + 1)).reverse.find? fits).getD bs.size
/-- Variables join a theorem without a word in its line. This counts the hypotheses (instances that are propositions among them) in the first k binders, and returns the premises that
concern nothing which the line reads, with the instances of closed type that do not exist, but for data of a class of ours that the line reads. -/
def hiddenPremises (ours : Name → Bool) (type : Expr) (k : Nat) : MetaM (Nat × List Expr) :=
  forallBoundedTelescope type k fun xs body => do
    let types ← xs.mapM inferType
    let mut read := xs.map fun x => body.containsFVar x.fvarId!
    for j in (List.range xs.size).reverse do
      if read[j]! then read := read.mapIdx fun i r => r || types[j]!.containsFVar xs[i]!.fvarId!
    let mut count := 0
    let mut out := []
    let mut settled : FVarIdSet := {}  -- instances of closed type
    for x in xs, d in types, j in [0:xs.size] do
      let inst := (← x.fvarId!.getBinderInfo).isInstImplicit
      let prop ← isProp d
      let closed := !d.hasAnyFVar (!settled.contains ·)
      if inst && closed then settled := settled.insert x.fvarId!
      if prop then count := count + 1
      let apart := !read[j]! && !(xs.zip read).any fun (y, r) => r && !settled.contains y.fvarId! && d.containsFVar y.fvarId!
      let used := types.any (·.containsFVar x.fvarId!)
      if !(if read[j]! then inst && closed && (prop || !d.getAppFn.constName?.any ours) else apart && (prop || inst || !used)) then continue
      let met ← withLCtx {} {} <| forallBoundedTelescope type j fun _ rest => do  -- with the earlier binders alone
        let d := rest.consumeMData.bindingDomain!
        if inst then return (← premisesOf (.forallE .anonymous d (.const ``True []) .instImplicit)).isSome
        try return !prop && (← synthInstance? (← mkAppM ``Nonempty #[d])).isSome catch _ => return false
      if !met then out := d :: out
    return (count, out)

/-- A closed proposition of ours that the statement asserts under itself as a premise. The walk follows conjunctions, binders and our definitions. -/
partial def givesItself (ours : Name → Bool) (seen : IO.Ref NameSet) (given : List Name) (e : Expr) : MetaM (Option Name) := do
  match e.consumeMData.headBeta with
  | .forallE n d b i => withLocalDecl n i d fun x => givesItself ours seen (conjuncts d ++ given) (b.instantiate1 x)
  | e =>
    if let some (a, b) := e.and? then return (← givesItself ours seen given a) <|> (← givesItself ours seen given b)
    let some c := e.getAppFn.constName? | return none
    if given.contains c then return some c
    let some (.defnInfo v) := (← getEnv).find? c | return none
    if !ours c || given.isEmpty && (← seen.get).contains c then return none
    if given.isEmpty then seen.modify (·.insert c)
    givesItself ours seen given ((v.value.instantiateLevelParams v.levelParams e.getAppFn.constLevels!).beta e.getAppArgs)

/-- The constants at the head of what a statement concludes. -/
partial def heads (e : Expr) : List Name :=
  match e.consumeMData.and? with
  | some (a, b) => heads a ++ heads b
  | none => if e.consumeMData.isForall then heads e.consumeMData.getForallBody else e.getAppFn.constName?.toList
/-- An instance of a class of ours that fits where another one does, with another value. -/
def rival (all : Array Name) (i : Name) : MetaM (Option Name) := all.findM? fun j => do
  if i == j then return false
  let a ← mkConstWithFreshMVarLevels i; let b ← mkConstWithFreshMVarLevels j
  let (xs, _, s) ← forallMetaTelescope (← inferType a); let (ys, _, t) ← forallMetaTelescope (← inferType b)
  if s.getAppFn.constName? != t.getAppFn.constName? || (← isProp s) then return false
  try return (← withTransparency .instances (isDefEq s t)) && !(← withTransparency .all (isDefEq (mkAppN a xs) (mkAppN b ys)))
  catch _ => return true

partial def leaves (type : Expr) : Nat :=
  match type.consumeMData.and? with
  | some (a, b) => leaves a + leaves b
  | none => 1

unsafe def main (args : List String) : IO UInt32 := do
  let [job] := args | do IO.eprintln "usage: Audit JOB"; return 2
  let items := (← IO.FS.lines job).map (·.splitOn " ")
  let pick (k : String) := items.filterMap fun l => if l.head! == k then some l.tail else none
  let roots := (pick "root").map (·.head!.toName)
  let allow := (pick "allow").map (·.head!.toName)
  let builds := (pick "build").map (" ".intercalate ·)
  let sources := ((pick "source").map (" ".intercalate ·)).toList
  initSearchPath (← findSysroot)
  let env ← importModules (#[{ module := `Mathlib }] ++ (pick "load").map fun l => { module := l.head!.toName }) {} (loadExts := false)
  let env ← loadTables env
  let oursM (m : Name) := roots.contains m.getRoot
  let ours (c : Name) := oursM (moduleOf env c)
  -- a row of allowed.txt serves a definition in the folder of its name alone (with its copies under Ml87, folders of ties that begin alike, and translations)
  let home (c : Name) := let (a, b) := (c.components, (moduleOf env c).components)
    if a.head! == `Refine then b.head! == `Refine && s!"{b[1]!}".startsWith s!"{a[1]!}"
    else a.head! == b.head! || b.head! == `Ml87 && b.contains a.head! || b.head! == `Rust && a.head!.getString!.front.isLower
  let allow := allow.filter fun c => !ours c || home c
  for c in allow do if ours c then IO.println s!"ALLOWED {c} {moduleOf env c}"
  let mut symbols : Std.HashSet String := {}  -- the symbols that the libraries declare in a scope
  let count ← IO.mkRef 0
  let problem (s : String) : IO Unit := do count.modify (· + 1); IO.println s!"PROBLEM {s}"
  let mut consts : Array Name := #[]
  let mut theorems := 0
  let mut modules := 0
  let mut withNotation : NameSet := (pick "tactic").foldl (·.insert ·.head!.toName) {}
  let table (kind : String) : NameMap (List Name) := (pick kind).foldl (fun s l => s.insert l.head!.toName (l.tail.map String.toName)) {}
  let rec pairs : List Name → List (Name × Name) | a :: b :: rest => (a, b) :: pairs rest | _ => []
  let (opens, entire, named) := (table "open", table "whole", table "named")
  let mut theirs : NameMap Name := {}
  let mut aliases : NameMap (List Name) := {}
  let mut offered : NameSet := {}  -- instances that a later file finds, at once or in a scope
  let mut ranked : Array Name := #[]  -- our instances, the scoped ones among them
  for m in env.header.moduleNames, md in env.header.moduleData do
    if oursM m then
      modules := modules + 1
      IO.println s!"MODULE {m}"
      -- a proof file may name a new tactic: a parser in the category of tactics, with a macro for that new syntax alone
      let entriesOf (t : Name) := (md.entries.find? (·.1 == t)).map (·.2) |>.getD #[]
      let tactics := (entriesOf `Lean.Parser.parserExtension).filterMap fun e =>
        match (unsafeCast e : ScopedEnvExtension.Entry Parser.ParserExtension.OLeanEntry) with
        | .global (.parser `tactic d _) => if m.components.contains `Proof then some d else none
        | _ => none
      let expands (e : EnvExtensionEntry) := match (unsafeCast e : ScopedEnvExtension.Entry KeyedDeclsAttribute.OLeanEntry) with
        | .global x => if tactics.contains x.key then some x.declName else none
        | _ => none
      let marked := m.getRoot == `Standards && allow.contains m  -- a listed file of the standards may declare symbols, whose text the lint knows
      let forTactics := tactics ++ (entriesOf `Lean.Elab.macroAttribute).filterMap expands
      for e in entriesOf `Lean.aliasExtension do
        let (a, c) : Name × Name := unsafeCast e
        aliases := aliases.insert c (a :: aliases.getD c [])
      for e in entriesOf `Lean.Meta.defaultInstanceExtension do
        let x : DefaultInstanceEntry := unsafeCast e
        if !ours x.className then problem s!"instance: {m} makes {x.instanceName} a default for the class {x.className} of a library"
      for e in entriesOf `Lean.Meta.instanceExtension do
        let x := match (unsafeCast e : ScopedEnvExtension.Entry InstanceEntry) with | .global x => x | .scoped _ x => x
        if let some c := x.globalName? then
          offered := offered.insert c
          if ours c then ranked := ranked.push c
          if !ours c && !allow.contains c then problem s!"instance: {m} changes the rank of {c}, which lies in a library"
      for (table, entries) in md.entries do
        -- a local notation leaves the name of its syntax kind in the parser's table, and nothing that a later file can use
        let entries := if table != `Lean.Parser.parserExtension then entries else entries.filter fun e =>
          match (unsafeCast e : ScopedEnvExtension.Entry Parser.ParserExtension.OLeanEntry) with
          | .global (.kind _) => false
          | .global (.token _) => tactics.isEmpty
          | .global (.parser _ d _) => !tactics.contains d
          | _ => true
        let entries := if table != `Lean.Elab.macroAttribute then entries else entries.filter (expands · |>.isNone)
        if barredTables.contains table && !entries.isEmpty && !(marked && symbolTables.contains table) then problem s!"meta: {m} extends {table}"
      for ci in md.constants do
        consts := consts.push ci.name
        if ci.isTheorem && !ci.name.isInternalDetail then theorems := theorems + 1
        if ci.isUnsafe && !(ci.name.isStr && ci.name.getString!.startsWith "_unsafe_rec") then
          problem s!"unsafe: {m} declares {ci.name}"
        let named := ci.type.getUsedConstants
        if named.any notationTypes.contains && !forTactics.contains ci.name && !marked then
          withNotation := withNotation.insert m
          if !m.components.contains `Proof then problem s!"meta: {m} declares the notation {ci.name}"
        let metaModule (c : Name) := [`Lean, `Aesop, `Qq].contains (moduleOf env c).getRoot && moduleOf env c != `Lean.Data.RArray || [``Syntax, ``TSyntax].contains c && !ci.name.isInternalDetail
        if named.any metaTypes.contains || named.any metaModule && !named.any notationTypes.contains then
          problem s!"meta: {m} declares the meta program {ci.name}"
    else
      for e in (md.entries.find? (·.1 == `Lean.aliasExtension)).map (·.2) |>.getD #[] do
        let (a, c) : Name × Name := unsafeCast e
        theirs := theirs.insert a c
      for e in (md.entries.find? (·.1 == `Lean.Parser.parserExtension)).map (·.2) |>.getD #[] do
        if let .scoped _ (.token x) := (unsafeCast e : ScopedEnvExtension.Entry Parser.ParserExtension.OLeanEntry) then symbols := symbols.insert x.trimAscii.copy
      if !libraries.contains m.getRoot then problem s!"import: {m} lies in no known library"
      let path := toString (← findOLean m)
      if builds.any (path.startsWith ·) then problem s!"import: {m} has a library's name and lies in this development"
  let instances : NameSet := consts.foldl (init := {}) fun s c => if isInstanceCore env c then s.insert c else s
  -- instance search below sees the libraries' instances alone
  let whole := env
  let env := instanceExtension.modifyState env fun s => consts.foldl (init := s) fun s c =>
    if s.instanceNames.contains c then s.eraseCore c else s
  let ctx : Core.Context := { fileName := "<audit>", fileMap := default, maxHeartbeats := 0, maxRecDepth := 8192 }
  let mut entered : NameSet := {}  -- our types into which a coercion leads
  for c in consts do
    let some (.defnInfo v) := env.find? c | continue
    if (classOf env v.type).any coercions.contains then
      if let some k := v.type.getForallBody.getAppArgs.back?.bind (·.consumeMData.getAppFn.constName?) then entered := entered.insert k
      if !allow.contains c && (← (foreignCoercion ours v.type).run'.toIO ctx { env }).1 then
        problem s!"instance: {moduleOf env c} declares {c}, a coercion that can lead from a type of the libraries to another"
  for (c, names) in aliases do  -- an alias of a library constant leaves no name of ours in a statement
    if !ours c && !allow.contains c then
      if let (some s, _) ← (shadows ours theirs names c).run'.toIO ctx { env } then problem s!"alias: {names} for {c} shadows {s}"
  let mut checked : NameSet := {}
  let mut open_ : NameSet := {}
  let mut walked : NameSet := {}
  let mut verdicts : Std.HashMap Expr Bool := {}
  let seen ← IO.mkRef ({} : NameSet)
  let lies (c part : Name) := (moduleOf env c).components.contains part
  let shownNames : Std.HashMap String (Array Name) := consts.foldl (init := {}) fun h c =>
    if c.isStr && !lies c `Proof && !(env.find? c).any (·.isTheorem) then h.insert c.getString! ((h.getD c.getString! #[]).push c) else h
  let inhabited : NameSet := consts.foldl (init := {}) fun s c => match env.find? c with  -- types of which we define a value
    | some (.defnInfo v) => (conjuncts v.type).foldl (·.insert ·) s
    | _ => s
  let ofOurs := ranked.filter fun c => (env.find? c).any (·.type.getForallBody.getAppFn.constName?.any ours)
  for l in pick "top" do
    let (t, m) := (l[0]!.toName, l[1]!.toName)
    let some ci := env.find? t | problem s!"top: {t} does not exist"; continue
    if !ci.isTheorem then problem s!"top: {t} is not a theorem"; continue
    if moduleOf env t != m then problem s!"top: {t} lies in {moduleOf env t} and not in {m}"; continue
    let (read, _) ← (reads ours ci.type).run'.toIO ctx { env }
    if (← (saysNothing ours ci.type).run'.toIO ctx { env }).1 then problem s!"top: the statement of {t} reduces to True"
    let text ← sourceOf sources env t false
    if text.isEmpty then problem s!"top: the source of {t} was not found"
    let ((count, hidden), _) ← (hiddenPremises ours ci.type (unshown ci.type text)).run'.toIO { ctx with maxHeartbeats := 100000000 } { env := whole }
    for d in hidden do
      if !allow.contains m && !d.constName?.any (fun k => allow.contains k || inhabited.contains k) then problem s!"top: {t} takes a premise that its line does not show: {d.getUsedConstants.toList.take 6}"
    if let (some c, _) ← (givesItself ours seen [] ci.type).run'.toIO ctx { env } then problem s!"top: {t} draws {c} from itself"
    -- a nearer definition, away from the theorem, in place of one that an outer or an opened namespace shows
    for c in heads ci.type do
      if !ours c || lies c `Statement || (moduleOf env c).getPrefix.isPrefixOf m.getPrefix || !c.isStr || allow.contains c then continue
      let opened := ((← sourceOf sources env t true true).splitOn "\n").filter fun l => lies c `Proof && l.startsWith "open "
      let words := (text.split fun x => !isIdRest x && x != '.').toList.map fun w => "." ++ w.copy
      let fits (s : Name) := s != c && words.any (fun w => s!".{s}".endsWith w && s!".{c}".endsWith w) && imports env m (moduleOf env s) && (env.find? s).map (·.type) == (env.find? c).map (·.type) && (lies s `Statement && s.getPrefix.isPrefixOf c ||
        s.getPrefix.isStr && opened.any fun l => (l.splitOn " ").any fun w => (w.splitOn ".").getLast! == s.getPrefix.getString!)
      if let some s := (shownNames.getD c.getString! #[]).find? fits then
        problem s!"top: {t} proves {c} of {moduleOf env c}, and its line can be read as {s}"
    for i in ci.type.getUsedConstants do
      if ofOurs.contains i && !lies i `Statement && !allow.contains i then
        if let (some j, _) ← (rival (ofOurs.filter (lies · `Statement)) i).run'.toIO { ctx with maxHeartbeats := 40000000 } { env } then
          problem s!"top: {t} takes the instance {i}, and a statement file gives {j}"
    if withNotation.contains m then problem s!"top: {t} lies in a module that has notation or uses a tactic of ours"
    for c in read do
      if checked.contains c then continue
      checked := checked.insert c
      if withNotation.contains (moduleOf env c) then problem s!"statement: {t} reads {c}, whose module has notation or uses a tactic of ours"
      if allow.contains c then continue
      if lies c `Proof && ofOurs.contains c then
        if let (some j, _) ← (rival ofOurs c).run'.toIO { ctx with maxHeartbeats := 40000000 } { env } then
          problem s!"statement: {t} reads the instance {c} of a proof file, beside {j}"
      if let (some s, _) ← (if written env c then shadows ours theirs (aliases.getD c []) c entered else pure none).run'.toIO ctx { env } then
        problem s!"statement: {t} reads {c}, which shadows {s}"
      let user := privateToUserName c
      if written env c && env.contains user.getPrefix && !ours user.getPrefix then
        problem s!"statement: {t} reads {c}, a new name under {user.getPrefix} of the libraries"
      if written env c && lies c `Proof && !ours c.getPrefix && user.isStr && symbols.contains user.getString! && user.getString!.front.toNat > 127 then
        problem s!"statement: {t} reads {c} of a proof file, whose name is a symbol of the libraries"
      let (over, _) ← (overrides ours c).run'.toIO { ctx with maxHeartbeats := 400000000 } { env }
      if over == some true then problem s!"statement: {t} reads {c}, which differs from the library's instance"
      if over == none then open_ := open_.insert c
      let some (.defnInfo v) := env.find? c | continue
      if !offered.contains c || over == some true then continue
      if over == none && (← (overridesUnfolded ours c).run'.toIO { ctx with maxHeartbeats := 400000000 } { env }).1 then
        problem s!"statement: {t} reads {c}, which differs from the library's instance once our values are unfolded"
      if over == none && (← (foreignInstance ours v.type).run'.toIO ctx { env }).1 then
        problem s!"statement: {t} reads {c}, which gives a class of the libraries to their types"
      let others := instanceExtension.modifyState whole fun s => if s.instanceNames.contains c then s.eraseCore c else s
      if (← (overrides ours c).run'.toIO { ctx with maxHeartbeats := 400000000 } { env := others }).1 == some true then
        problem s!"statement: {t} reads {c}, which differs from another instance at the same place"
    for c in read.push t do
      if walked.contains c then continue
      walked := walked.insert c
      let some x := env.find? c | continue
      for d in if c == t then x.type.getUsedConstants else uses env (node env c) do
        if ours d && written env d && moduleOf env d != moduleOf env c && !allow.contains d && !allow.contains c then
          if let (some s, _) ← (hides ours theirs (opens.getD (moduleOf env c) []) (entire.getD (moduleOf env c) []) (pairs (named.getD (moduleOf env c) [])) (aliases.getD d []) c d).run'.toIO ctx { env } then
            problem s!"statement: {t} reads {d}, which hides {s} in {moduleOf env c}"
      let fields := if let .inductInfo v := x then v.ctors.filterMap fun k => (env.find? k).map (·.type) else []
      for e in x.type :: fields ++ (if x.isTheorem then [] else x.value?.toList) do
        for i in ← closedInstances env ours e do
          if !verdicts.contains i then
            verdicts := verdicts.insert i ((← (differs ours i).run'.toIO { ctx with maxHeartbeats := 400000000 } { env := whole }).1 == some true)
          if verdicts[i]! && !allow.contains c then problem s!"statement: {t} reads {c}, which takes {i.getAppFn} where a search finds another instance"
        if !e.getUsedConstants.any open_.contains then continue
        if let (some i, _) ← (overridesIn ours open_ e).run'.toIO { ctx with maxHeartbeats := 400000000 } { env } then
          problem s!"statement: {t} reads {i}, which differs from the library's instance where {c} uses it"
    IO.println s!"TOP {t} {m} reads {read.size}{if count > 0 then s!" and takes {count} hypotheses from variables" else ""}"
  -- closed propositions; those of Statement files are the claims, and the others may serve as steps
  let mut proved : NameSet := {}
  for c in consts do
    if let some (.thmInfo v) := env.find? c then
      proved := (conjuncts v.type).foldl (·.insert ·) proved
      if v.type.isForall && v.type.getForallBody.isConst && (conjuncts v.type.getForallBody).any ours then
        if let (some premises, _) ← (premisesOf v.type).run'.toIO { ctx with maxHeartbeats := 100000000 } { env := whole } then
          IO.println s!"RULE {v.type.getForallBody.constName!} {" ".intercalate (premises.map toString)}"
  for c in consts do
    let some x := env.find? c | continue
    if c.isInternalDetail && !(x.type.isProp && written env c) || !(x matches .defnInfo _ || x matches .inductInfo _) then continue
    if checked.contains c || lies c `Statement then
      IO.println s!"NAME {c} {moduleOf env c} {checked.contains c} {mixHash (hash (uses env c)) (((x.type :: x.value?.toList).mapM digest).run' {} |>.run |> hash)}"
    if x.type.isProp then
      let mark (s : String) := s.startsWith "Open:" || s.startsWith "Premise:"
      let mut state := if proved.contains c then "proved" else if checked.contains c then "read" else "unproved"
      if state == "unproved" && mark ((← findSimpleDocString? env c).getD "").trimAscii.copy then  -- the mark must stand in the source, before the claim
        let text ← sourceOf sources env c true
        if text.startsWith "/--" && mark (text.drop 3).trimAscii.copy then state := "marked"
      let parts := (x.value?.map conjuncts).getD []
      let shape := if some parts.length == x.value?.map leaves then "whole" else "partly"
      IO.println s!"CLAIM {c} {moduleOf env c} {state} {shape} {" ".intercalate (parts.map toString)}"
  IO.println s!"DONE modules {modules} constants {consts.size} theorems {theorems} problems {← count.get}"
  return if (← count.get) == 0 then 0 else 1
