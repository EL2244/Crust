import Challenge
/-! Prints writeup/lean.json: the bounds in numbers in the claims of Challenge (facts.py names the claims without one), with the conditions on counts under which it is stated, the
definitions of numbers that these use, and the constants of each suite. Terms are printed as Python expressions. An advantage or
probability is printed as adv('name'). Run by writeup/gen.py lean, which tidies the expressions. -/
open Lean Meta

structure Out where
  defs : Array (String × Json) := #[]
  seen : Std.HashMap Name Bool := {}
  names : Std.HashMap Name String := {}
  suite : Std.HashMap String Json := {}
  bounds : Array Json := #[]
abbrev M := StateRefT Out MetaM

/-- Advantages that stay closed; propositions on resources, printed with their numbers; definitions that no bound names. -/
def stop := ["assumed", "hardSum", "solves", "gap", "mlweAdv", "prfAdv"]
def uses := ["Run", "Uses", "Frugal", "FrugalM", "Cost"]
def more := [``Sylvanite.epsExt, ``Sylvanite.epsZkCl]
def ident (n : Name) : String :=
  String.join (n.eraseMacroScopes.getString!.toList.map fun c =>
    if c == '₀' then "0" else if c == '₁' then "1" else if c == '₂' then "2" else if c == '\'' then "_" else if c == 'λ' then "lam" else c.toString)
def isOf (ns : List Name) (e : Expr) : MetaM Bool := return ns.contains ((← whnfR (← inferType e)).getAppFn.constName?.getD .anonymous)
def isNum := isOf [``Nat, ``ENNReal, ``NNReal, ``PNat, ``Bool, ``Aeneas.Std.UScalar]
/-- A structure all of whose fields are numbers, such as the counts of calls. -/
partial def isRec (e : Expr) : MetaM Bool := do
  let some s := (← whnfR (← inferType e)).getAppFn.constName? | return false
  unless isStructure (← getEnv) s do return false
  (getStructureFields (← getEnv) s).allM fun f => do let x ← mkProjection e f; isNum x <||> isRec x
def lit (e : Expr) : MetaM (Option String) := do
  let .ok v := Kernel.whnf (← getEnv) {} e | return none
  return (v.rawNatLit?.map toString) <|> (if v.isConstOf ``Nat.zero then some "0" else if v.isConstOf ``true then some "1" else if v.isConstOf ``false then some "0" else none)

partial def term (s : Option Expr) (e : Expr) (fuel := 12) : M String := do
  let e ← zetaReduce e.consumeMData.headBeta
  let go (x : Expr) := term s x fuel
  let bin (o : String) (a b : Expr) := do return s!"({← go a} {o} {← go b})"
  let call (f : String) (xs : Array Expr) := do return s!"{f}({", ".intercalate (← xs.mapM go).toList})"
  let atom := pure s!"adv('{e.getAppFn.constName?.map ident |>.getD "?"}')"
  if let some n := e.nat? <|> e.rawNatLit? then return toString n
  if e.isFVar then return ident (← e.fvarId!.getUserName)
  match_expr e with
  | OfNat.ofNat _ n _ => go n
  | HAdd.hAdd _ _ _ _ a b => bin "+" a b | HMul.hMul _ _ _ _ a b => bin "*" a b
  | HPow.hPow _ _ _ _ a b => bin "**" a b | HSub.hSub _ _ _ _ a b => call "sub" #[a, b]
  | HDiv.hDiv t _ _ _ a b => if t.isConstOf ``Nat then bin "//" a b else bin "/" a b
  | Inv.inv _ _ a => return s!"(1 / {← go a})"
  | Max.max _ _ a b => call "max" #[a, b] | Min.min _ _ a b => call "min" #[a, b]
  | Nat.cast _ _ a => go a | PNat.val a => go a | ENNReal.ofNNReal a => go a
  | Nat.sqrt a => call "isqrt" #[a] | Sylvanite.Quantum.rt a => call "rt" #[a]
  | Top.top _ _ => return "inf"
  | Finset.sum _ _ _ r f => match_expr r with  -- over keys: the terms differ in the advantages only
    | Finset.range n => do
      let t ← go (f.beta #[mkNatLit 0])
      unless t == (← go (f.beta #[mkNatLit 1])) do return ← atom
      return s!"({← go n} * {t})"
    | _ => atom
  | Aeneas.Std.UScalar.val _ x => if x.hasFVar && !s.any (x.containsFVar ·.fvarId!) then go x else rest e go atom
  | ite _ c _ a b => match c.eq? with
    | some (_, x, .const ``true _) => return s!"({← go a} if {← go x} else {← go b})"
    | _ => atom
  | _ => rest e go atom
where
  rest (e : Expr) (go : Expr → M String) (atom : M String) : M String := do
  let small ← isOf [``Nat, ``Bool] e
  if small && !e.hasFVar then if let some v ← lit e then return v
  let record ← isRec e <&&> notM (isConstructorApp e)
  if record && !e.hasFVar then
    let fs := getStructureFields (← getEnv) (← whnfR (← inferType e)).getAppFn.constName!
    return s!"rec({", ".intercalate (← fs.mapM fun n => return s!"{ident n}={← go (← whnfCore (← mkProjection (← whnfD e) n))}").toList})"
  if let some s := s then if (small || record) && (e.abstract #[s]).hasFVar == false then  -- a constant of the suite
    let ctors := (← getConstInfoInduct (← inferType s).constName!).ctors
    let vs ← ctors.filterMapM fun c => do
      let x := e.replaceFVar s (mkConst c)
      return (← if record then some <$> term none x else lit x).map fun v => (ident c, Json.str v)
    if vs.length == ctors.length then
      let f := (if e.isAppOf ``Aeneas.Std.UScalar.val then e.appArg! else e).getAppFn.constName!
      let k := if [`Row, `SuiteId].contains (.mkSimple (ident f.getPrefix)) then ident f else s!"{ident f.getPrefix}_{ident f}"
      let old := (← get).suite
      let fits (k : String) := (old[k]?).all fun j => vs.all fun (c, v) => (j.getObjVal? c).toOption.all (· == v)
      let k := ((List.range 9).map fun i => if i == 0 then k else s!"{k}{i}").find? fits |>.getD k
      modify fun o => { o with suite := o.suite.insert k ((old.getD k (Json.mkObj [])).mergeObj (Json.mkObj vs)) }
      return s!"S.{k}"
  let some f := e.getAppFn.constName? | match e with
    | .proj t i x => do
      let x' ← whnfD x
      if x'.getAppFn.isConst && (← isConstructorApp x') then go (← whnfCore (e.updateProj! x')) else
      if ← isRec x then return s!"{← go x}.{ident (getStructureFields (← getEnv) t)[i]!}" else atom
    | _ => atom
  let args := e.getAppArgs
  if stop.contains (ident f) then return ← atom
  if let some (.ctorInfo c) := (← getEnv).find? f then
    if ← isRec e then
      let fs := getStructureFields (← getEnv) c.induct
      return s!"rec({", ".intercalate (← (fs.zip args[c.numParams:]).mapM fun (n, x) => return s!"{ident n}={← go x}").toList})"
  if let some p ← getProjectionFnInfo? f then if args.size == p.numParams + 1 && !p.fromClass then
    let x ← zetaReduce args.back!
    if (x.isFVar || (← isRec x)) && !(← isConstructorApp (← whnfR x)) then
      return s!"{← go x}.{ident f}"
  if fuel == 0 then return ← atom
  if ← named f then
    return s!"{(← get).names.getD f ""}({", ".intercalate (← (← args.filterM fun a => isNum a <||> isRec a).mapM go).toList})"
  let e' ← whnfCore e
  let some e' ← (if e' != e then pure (some e') else do
    if let some p ← getProjectionFnInfo? f then
      if let some x := args[p.numParams]? then
        let x' ← whnfD x
        if ← isConstructorApp x' then return some (← whnfCore (← unfoldDefinition (mkAppN e.getAppFn (args.set! p.numParams x'))))
    unfoldDefinition? e) | atom
  let r ← term s e' (fuel - 1)
  if r.startsWith "adv(" && !stop.any (r == s!"adv('{·}')") then atom else return r
  /-- Whether f is a definition in numbers alone; it is then printed once and called by name. -/
  named (f : Name) : M Bool := do
    if let some b := (← get).seen[f]? then return b
    modify fun o => { o with seen := o.seen.insert f false }
    let some (.defnInfo d) := (← getEnv).find? f | return false
    if (← getProjectionFnInfo? f).isSome || !(`Sylvanite).isPrefixOf f then return false
    lambdaTelescope d.value fun xs b => do
      unless (← isNum b) || (← isRec b) do return false
      let t ← term none b
      let parts := (t.splitOn "adv('").tail.map fun x => (x.splitOn "'").head!
      if t.startsWith "adv(" || !parts.all (fun x => stop.contains x) then return false
      let others ← (← xs.filterM fun a => notM (isNum a <||> isRec a)).mapM fun x => return ident (← x.fvarId!.getUserName)
      if others.any fun x => (t.splitOn s!"{x}.").dropLast.any (fun y => y.isEmpty || !y.back.isAlphanum) then return false
      let ps ← (← xs.filterM fun a => isNum a <||> isRec a).mapM fun x => return ident (← x.fvarId!.getUserName)
      let k := if (← get).defs.any (·.1 == ident f) then s!"{ident f.getPrefix}_{ident f}" else ident f
      modify fun o => { o with seen := o.seen.insert f true, names := o.names.insert f k, defs := o.defs.push (k, Json.arr #[f.toString, toJson ps, t]) }
      return true

/-- The statement that a definition or the fields of a structure of propositions stand for. -/
def opened (e : Expr) (k : String → Expr → M α) : M (Array α) := do
  let some f := e.getAppFn.constName? | return #[]
  if isStructure (← getEnv) f then
    withLocalDeclD `x e fun x => do (getStructureFields (← getEnv) f).mapM fun g => do k s!".{g}" (← inferType (← mkProjection x g))
  else if (← getProjectionFnInfo? f).isSome then let e' ← whnfD e; if e' == e then return #[] else return #[← k "" e']
  else if !(`Sylvanite).isPrefixOf f then return #[]
  else match ← unfoldDefinition? e with | some e' => return #[← k s!"/{ident f}" e'] | none => return #[]

/-- The relations between numbers in a hypothesis. -/
partial def relations (s : Option Expr) (e : Expr) (fuel := 6) : M (Array String) := do
  let e ← zetaReduce e.consumeMData.headBeta
  let rel (o : String) (l r : Expr) := do if (← isNum l) || (← isRec l) then return #[s!"{← term s l} {o} {← term s r}"] else return #[]
  if let .forallE _ (.const ``Bool _) b _ := e then return ← relations s (b.instantiate1 (mkConst ``false)) fuel
  match_expr e with
  | LE.le _ _ a b => rel "<=" a b | LT.lt _ _ a b => rel "<" a b | Eq _ a b => rel "==" a b
  | Nat.le a b => rel "<=" a b
  | And a b => return (← relations s a fuel) ++ (← relations s b fuel)
  | Or a _ => relations s a fuel  -- the first of the choices
  | _ => if fuel == 0 || !(← isProp e) then return #[] else return (← opened e fun _ x => relations s x (fuel - 1)).flatten

partial def walk (path : String) (s : Option Expr) (given : Array String) (e : Expr) (fuel := 8) : M Unit := do
  let e ← zetaReduce e.consumeMData.headBeta
  let under (n : Name) (t b : Expr) := withLocalDeclD n t fun x => do
    let s := if s.isNone && [``Sylvanite.SuiteId, ``Sylvanite.Claim.PwId].any t.isConstOf then some x else s
    walk path s (given ++ (← relations s t).filter fun r => (r.splitOn "adv(").length == 1) (b.instantiate1 x) fuel
  let row (of : Expr) (b : String) := unless b.startsWith "adv(" && !b.contains ' ' do
    let r := Json.arr #[path, of.getAppFn.constName?.map ident |>.getD "?", b, toJson given]
    modify fun o => if o.bounds.contains r then o else { o with bounds := o.bounds.push r }
  match e with
  | .forallE n t b _ => under n t b
  | _ => match_expr e with
  | And a b => walk path s given a fuel; walk path s given b fuel
  | Exists t p => under p.bindingName! t p.bindingBody!
  | LE.le t _ a b => if t.isConstOf ``ENNReal then row a (← term s b)
  | _ =>
    let f := e.getAppFn.constName?.map ident |>.getD ""
    if uses.contains f then unless f == "Cost" && [".runs", ".searches", "Brisk"].all (fun w => (path.splitOn w).length == 1) do
      let counts ← e.getAppArgs.filterM (isNum ·)
      unless counts.isEmpty do row e s!"({", ".intercalate (← counts.mapM (term s ·)).toList},)"
    else if fuel > 0 then discard <| opened e fun p x => walk (path ++ p) s given x (fuel - 1)

run_meta do
  let claims := (← getEnv).constants.fold (init := #[]) fun a n c => if n.getPrefix == `Sylvanite.Claim && c.isTheorem && ident n ∉ ["correct", "fault"] then a.push n else a
  let (_, o) ← (do
    for n in claims.qsort Name.lt do walk (ident n) none #[] (← getConstInfo n).type
    for n in more do discard <| term.named n : M Unit).run {}
  let lines (xs : Array String) := ",\n".intercalate xs.toList
  let obj (xs : Array (String × Json)) := lines (xs.map fun (k, v) => s!"{toJson k}: {v.compress}")
  IO.println ("{\"defs\": {\n" ++ obj o.defs ++ "},\n\"suite\": {\n" ++ obj (o.suite.toArray.qsort (·.1 < ·.1)) ++ "},\n\"bounds\": [\n" ++
    lines (o.bounds.map (·.compress)) ++ "]}")
