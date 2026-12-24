/-
lean --run Reach.lean FILE, for run.py. FILE has lines "import MODULE...", "skip DEF..." and "GROUP : THEOREM... : ENTRY...".
Prints "named THEOREM F" if the conclusion of the theorem names the translated item F, "reach GROUP F" if an entry of the group is F
or calls it, and "apart GROUP THEOREM" if Sylvanite/Solution is imported and its proofs do not use the theorem. Hypotheses,
disjunctions, equivalences, proofs and the skipped definitions are not looked at.
-/
import Lean
open Lean Meta

def modOf (env : Environment) (n : Name) : Name :=
  (env.getModuleIdxFor? n).map (env.header.moduleNames[·]!) |>.getD .anonymous
def isGen (env : Environment) (n : Name) : Bool := (`Sylvanite.Gen).isPrefixOf (modOf env n) || modOf env n == `Sylvanite.TCB.Ct.Code
def isOurs (env : Environment) (n : Name) : Bool := (`Sylvanite).isPrefixOf (modOf env n) && !isGen env n

structure St where
  found : NameSet := {}
  defs : NameSet := {}
  props : Std.HashSet Expr := {}

abbrev M := ReaderT NameSet (StateRefT St MetaM)

/-- A term that is not a logical connective: the translated items in it and in the definitions that it uses. -/
partial def atom (e : Expr) : M Unit := do
  let env ← getEnv
  -- A method selected from the record of a trait implementation.
  let picks ← IO.mkRef #[]
  e.forEach fun t => do
    let some p := t.getAppFn.constName? >>= env.getProjectionFnInfo? | return
    let some r := t.getAppArgs[p.numParams]? | return
    unless r.hasLooseBVars || !r.getAppFn.isConst || !isGen env p.ctorName do picks.modify (·.push (p, r))
  for (p, r) in ← picks.get do
    let r ← withTransparency .instances (whnf r)
    if r.isAppOf p.ctorName then
      if let some f := r.getAppArgs[p.numParams + p.i]!.eta.getAppFn.constName? then
        if isGen env f then modify fun s => { s with found := s.found.insert f }
  for n in e.getUsedConstants do
    if (← read).contains n || (← get).defs.contains n then continue
    modify fun s => { s with defs := s.defs.insert n }
    if isGen env n then modify fun s => { s with found := s.found.insert n }
    else if isOurs env n then
      if let some (.defnInfo d) := env.find? n then
        -- What a predicate inside a term names does not count.
        if d.type.getForallBody.isProp then pure () else atom d.value

/-- A claim, or the type of a witness that an existential claim provides. -/
partial def claim (e : Expr) : M Unit := do
  let e := (← instantiateMVars e).consumeMData.headBeta
  if (← get).props.contains e then return
  modify fun s => { s with props := s.props.insert e }
  let env ← getEnv
  let under (p : Expr) : M Unit := do
    let .forallE n t _ _ ← whnf (← inferType p) | atom p
    withLocalDeclD n t fun x => claim (mkApp p x)
  match e with
  | .letE _ _ v b _ => claim (b.instantiate1 v)
  | .forallE n t b _ => withLocalDeclD n t fun x => claim (b.instantiate1 x)
  | _ =>
    let .const c us := e.getAppFn | atom e
    let args := e.getAppArgs
    if (← read).contains c then return
    if c == ``And then args.forM claim
    else if c == ``Exists then
      -- `∃ r, f = g r`, such as `∃ r, f = ok r`, does not fix the value of f.
      let returns : Bool := match args[1]! with
        | .lam _ _ b _ => b.isAppOfArity ``Eq 3 && b.appArg!.isApp && b.appArg!.appArg! == .bvar 0 && !b.appFn!.hasLooseBVars
        | _ => false
      unless returns do claim args[0]!; under args[1]!
    else if c == ``Nonempty then claim args[0]!
    else if c == `Aeneas.Std.WP.spec && args.size == 3 then
      if (match args[2]! with | .lam _ _ b _ => b.hasLooseBVars | _ => true) then atom args[1]!; under args[2]!
    else if !isOurs env c then
      if [``Eq, ``LE.le, ``LT.lt].contains c && args.back! != args.pop.back! then atom e
    else match env.find? c with
      | some (.defnInfo _) =>
        if ← isProp e then
          match ← unfoldDefinition? e (ignoreTransparency := true) with
          | some e' => claim e'
          | none => atom e
      | some (.inductInfo i) =>
        if isStructure env c then
          let t ← instantiateForall (← inferType (mkConst i.ctors.head! us)) args
          forallTelescope t fun xs _ => xs.forM fun x => do claim (← inferType x)
      | _ => pure ()

/-- The record of a trait implementation: the structure and its fields. -/
def record (env : Environment) (d : DefinitionVal) : Option (Name × Array Expr) := do
  let b := d.value.getLambdaBody
  let .ctorInfo c ← env.find? (← b.getAppFn.constName?) | none
  guard (d.name.components.contains `Insts || (`Aeneas.Std.core).isPrefixOf c.induct)
  guard (isStructure env c.induct && b.getAppNumArgs == c.numParams + c.numFields)
  return (c.induct, b.getAppArgs.extract c.numParams)

/-- What the entries call. A method in a trait record counts once some reached code selects that method. -/
unsafe def reach (env : Environment) (roots : List Name) (given : NameSet) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut used : Std.HashSet (Name × Nat) := {}
  let mut later : Array (Name × Nat × Expr) := #[]
  let mut todo : List Expr := roots.map mkConst
  while !todo.isEmpty do
    while !todo.isEmpty do
      let e := todo.head!; todo := todo.tail
      let projs := (e.forEach (m := StateT (List (Name × Nat)) BaseIO) fun
        | .proj s i _ => modify ((s, i) :: ·)
        | _ => pure ()).run []
      for p in (unsafeBaseIO projs).2 do used := used.insert p
      for n in e.getUsedConstants do
        if seen.contains n || given.contains n then continue
        seen := seen.insert n
        let m := modOf env n
        unless (`Sylvanite).isPrefixOf m || (`Aeneas).isPrefixOf m do continue
        let some (.defnInfo d) := env.find? n | continue
        match record env d with
        | some (s, fs) => later := later ++ fs.mapIdx fun i f => (s, i, f)
        | none => todo := d.value :: todo
    let (now, rest) := later.partition fun (s, i, _) => used.contains (s, i)
    todo := now.toList.map (·.2.2); later := rest
  return seen

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let lines := (← IO.FS.lines args.head!).toList.map fun l => (l.splitOn " ").filter (· != "")
  let after (k : String) := (lines.filter (·.head? == some k)).flatMap fun l => l.tail.map String.toName
  let env ← importModules ((after "import").toArray.map fun m => { module := m }) {} (loadExts := true)
  let skip := (after "skip").foldl (·.insert ·) ({} : NameSet)
  -- What the proofs of the claims use.
  let mut ours : Std.HashMap Name ConstantInfo := {}
  let mut todo : List Name := []
  for (m, d) in env.header.moduleNames.zip env.header.moduleData do
    if (`Sylvanite).isPrefixOf m && !(`Sylvanite.Gen).isPrefixOf m then for c in d.constants do ours := ours.insert c.name c
    if (`Sylvanite.Solution).isPrefixOf m then todo := d.constNames.toList ++ todo
  let claims := !todo.isEmpty
  let mut under : Std.HashSet Name := {}
  while !todo.isEmpty do
    let n := todo.head!; todo := todo.tail
    if under.contains n then continue
    let some c := ours[n]? | continue
    under := under.insert n
    todo := c.getUsedConstantsAsSet.toList ++ todo
  let act : MetaM Unit := do
    for n in skip.toList do discard <| getConstInfo n
    for l in lines do
      let [[g], thms, entries] := l.splitOn ":" | continue
      let mut given : NameSet := {}
      for t in thms do
        if claims && !under.contains t.toName then IO.println s!"apart {g} {t}"
        let ci ← getConstInfo t.toName  -- a theorem, or a definition whose type is a structure of claims
        let (_, s) ← ((claim ci.type).run skip).run {}
        for n in s.found.toList do
          IO.println s!"named {t} {n}"
          -- A function that the statement names but that is no entry is one in whose terms the entries are described.
          if let some (.defnInfo d) := env.find? n then
            if d.type.isForall && d.type.getForallBody.isAppOf `Aeneas.Std.Result && !entries.contains n.toString then
              given := given.insert n
          -- An instance of an interface (Hasher, Perm) names its functions.
          if let some (.defnInfo d) := env.find? n then
            if isClass env (d.type.getForallBody.getAppFn.constName?.getD .anonymous) then
              for m in d.value.getUsedConstants do if isGen env m then IO.println s!"named {t} {m}"
      for n in (reach env (entries.map String.toName) given).toList do
        if isGen env n then IO.println s!"reach {g} {n}"
  discard <| act.run'.toIO { fileName := "", fileMap := default, maxHeartbeats := 0, maxRecDepth := 100000 } { env }
  return 0
