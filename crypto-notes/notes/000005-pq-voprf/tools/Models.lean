/-
lean --run Models.lean ALLOW PREFIX [proved] MODULE...: fails if a definition in a module under PREFIX mentions a constant from outside
  PREFIX, Gen, TCB.Model and TCB.Ct.Prim that is neither in models.tested, with the same integer types, nor in ALLOW (beside it). With
  "proved", the theorems under TCB.Lib must also determine each such constant of the Aeneas library that ALLOW lacks (`determined`).
lean --run Models.lean list MODULE... -- PROBE...: what the probes mention; then, for the substitute library of tools/cosim/fast, which
  is the one module Aeneas, the definitions that they never reach.
-/
import Lean
open Lean Meta

/-- The constants of e with the integer types they are applied to. Proofs do not change what the code computes. -/
partial def consts (e : Expr) : StateRefT (Std.HashSet (Name × String)) MetaM Unit := do
  let seen ← IO.mkRef ({} : Std.HashSet Expr)
  let short (n : Name) := (n.replacePrefix `Aeneas.Std .anonymous).toString (escape := false)
  let rec go (e : Expr) : StateRefT (Std.HashSet (Name × String)) MetaM Unit := do
    if (← seen.get).contains e then return
    seen.modify (·.insert e)
    match e with
    | .const n _ => modify (·.insert (n, short n))
    | .app .. => unless ← isProof e do
        e.getAppArgs.forM go
        let .const n _ := e.getAppFn | go e.getAppFn
        let types := e.getAppArgs.toList.filterMap fun a => match a.constName? with
          | some (.str p s) => if p == `Aeneas.Std.UScalarTy || p == `Aeneas.Std.IScalarTy then some s else none
          | _ => none
        modify (·.insert (n, " ".intercalate (short n :: types)))
    | .lam .. | .letE .. => lambdaLetTelescope e fun xs b => do
        for x in xs do
          go (← inferType x)
          if let some v := (← x.fvarId!.getDecl).value? (allowNondep := true) then go v
        go b
    | .forallE .. => forallTelescope e fun xs b => do (for x in xs do go (← inferType x)); go b
    | .mdata _ b | .proj _ _ b => go b
    | _ => pure ()
  go e

/-- The words in which the theorems are stated: outcomes, values and ranges. -/
def words := [`Result.ok, `Result.fail, `Result.div, `UScalar.val, `IScalar.val, `Slice.val, `Array.val, `alloc.vec.Vec.val,
  `UScalarTy.numBits, `IScalarTy.numBits, `Usize.max, `UScalar.cMax].map (`Aeneas.Std ++ ·)
/-- Functions that lose nothing of a value. Of the monad, translated code uses only bind. -/
def injective := [``Monad.toBind, ``id, ``some, `Lib.uval, `Lib.pairVal, `Lib.toArrayVal] ++ (words.take 8).eraseIdx 2
def arity (f : Expr) : MetaM Nat := return (((← getEnv).find? f.getAppFn.constName).map (·.type.getForallArity)).getD 0
/-- One of these, short of its last argument, or any function into any type. -/
def reads (f : Expr) : MetaM Bool := do
  if f.isFVar then return (← inferType f).getForallBody.isFVar
  return injective.contains f.eta.getAppFn.constName && f.eta.getAppNumArgs + 1 == (← arity f.eta)
/-- For each relation, the places of the model, and those that must hold a function of the given list. -/
def relations : List (Name × List Nat × List Nat × List Nat) :=
  [(``Eq, [1, 2], [], []), (`Lib.Does, [2], [3], []), (`Lib.DoesMut, [4], [5, 6], [7]), (`Lib.Plain, [1], [], []),
   (`Lib.Indexes, [4], [5], [6]), (`Lib.Compares, [2], [1], []), (`Rust.Ty.Bitwise, [4], [], []), (`Rust.Ty.HasBits, [1], [], []),
   (`Rust.Ty.RotatedRight, [1, 3], [], [])]
def premises := [`Lib.Plain, `Lib.Indexes, `Lib.Decides, `Lib.Ends, `Lib.sameLen]

/-- A clause about a model: all of it, or one of `parts` (the fields of its value, or the cases of an argument), in terms of `uses`. -/
structure Clause where
  model : Name
  part : Option Name := none
  parts : List Name := []
  uses : Array Name := #[]

/-- The constructors of the type t whose fields have types that k accepts. -/
def ctorsWith (t : Expr) (k : List Expr → MetaM Bool) : MetaM (List Name) := do
  let some (.inductInfo d) := (← getEnv).find? t.getAppFn.constName | return []
  if d.numIndices > 0 then return []
  d.ctors.filterM fun c => do
    forallTelescope (← instantiateForall (← inferType (mkConst c t.getAppFn.constLevels!)) (t.getAppArgs.take d.numParams)) fun xs _ => do
      k (← xs.toList.mapM inferType)
partial def inhabited (t : Expr) (above : List Name := []) : MetaM Bool := do
  let t ← whnfR t
  if t.isFVar || t.isSort || [``BitVec, ``String, `Aeneas.Std.Result, `Aeneas.Std.Slice, `Aeneas.Std.alloc.vec.Vec].contains t.getAppFn.constName then return true
  if t.isAppOfArity `Aeneas.Std.Array 2 then return ← inhabited t.appFn!.appArg! above
  if t.isForall then return ← forallTelescope t fun _ b => inhabited b above
  if above.contains t.getAppFn.constName then return false
  return !(← ctorsWith t fun ts => ts.allM (inhabited · (t.getAppFn.constName :: above))).isEmpty

/-- The models that e shows whole, through injective functions, at arguments that are distinct variables. -/
partial def subject (e : Expr) (field : Option (Name × List Name) := none) : MetaM (List Clause) := do
  let env ← getEnv
  let (f, args) := (e.getAppFn.constName, e.getAppArgs)
  if injective.contains f || f == ``decide then
    if args.size != (← arity e) then return []
    return ← subject args[if f == ``decide then 0 else args.size - 1]! field
  if [``List.map, ``Option.map].contains f then return ← if ← pure (args.size == 4) <&&> reads args[2]! then subject args[3]! field else pure []
  if f == ``bne then return ← subject (mkAppN (mkConst ``BEq.beq e.getAppFn.constLevels!) args) field
  unless e.getAppFn.isConst do return []
  let record := (env.getProjectionFnInfo? f).map (·.numParams)
  let mut (seen, found, case) : Array Expr × List Clause × Option (Name × List Name) := (#[], [], none)
  for (a, i) in args.toList.zipIdx do
    if record.any (i ≤ ·) then continue
    if ← isType a <||> isProof a then if a.isFVar then continue else return []
    let c := a.getAppFn.constName
    let empty (t : Expr) := (env.find? t.getAppFn.constName).any fun | .inductInfo d => d.ctors.isEmpty | _ => false
    let cases ← if env.find? c matches some (.ctorInfo _) then some <$> ctorsWith (← whnfR (← inferType a)) fun ts => pure !ts.any empty
      else pure (if (words.take 3).contains c then some (words.take 3) else none)
    if cases.isSome then
      if case.isSome then return []
      case := some (c, cases.get!)
    else if (env.find? c).isSome && !env.isProjectionFn c then  -- an array is indexed through its slice
      unless i == 4 && [`index, `index_mut].any (f == `Aeneas.Std.core.array.Array ++ ·) do return []
      found := found ++ (← subject a); continue
    for x in if cases.isSome || env.isProjectionFn c then a.getAppArgs else #[a] do
      if ← isType x then continue
      if !x.isFVar || seen.contains x then return []
      seen := seen.push x
  if case.isSome && field.isSome then return []
  if let some n := record then
    let fields := (getStructureFields env f.getPrefix).toList
    if field.isSome && fields.length > 1 && field.any (·.2.length > 1) then return []
    let part := case <|> if fields.length > 1 then some (f.componentsRev.head!, fields) else field
    return found ++ (← subject args[n]! part)
  let part := case <|> field
  return { model := f, part := part.map (·.1), parts := (part.map (·.2)).getD [] } :: found

/-- The clauses of a statement. Its premises are of the listed kinds, about variables, or are arguments of the model. -/
partial def clauses (e : Expr) (bound : Array Expr := #[]) : MetaM (List Clause) := do
  if let some (a, b) := e.and? then return (← clauses a bound) ++ (← clauses b bound)
  if e.isForall then return ← forallTelescope e fun xs b => clauses b (bound ++ xs)
  let some (_, places, readers, sames) := relations.find? (·.1 == e.getAppFn.constName) | return []
  let args := e.getAppArgs
  unless (← readers.allM (reads args[·]!)) && sames.all fun i =>
    args[i]!.isFVar || [`Lib.always, `Lib.sameLen, `Lib.pairSameLen].contains args[i]!.getAppFn.constName do return []
  places.flatMapM fun i => do
    for x in bound do
      let t ← inferType x
      let env ← getEnv
      let ofModel := args[i]!.find? fun a => (`Aeneas).isPrefixOf a.getAppFn.constName && a.getAppArgs.contains x
      -- Two premises of one kind about one variable could contradict each other.
      let about (p : Expr) := p.getAppArgs.filterM fun v => pure v.isFVar <&&> notM (isType v)
      let again ← bound.anyM fun y => do let p ← inferType y; return y != x && p.getAppFn == t.getAppFn && (← about p).any (← about t).contains
      unless ← if !(← isProp t) then inhabited t else if ofModel.isSome then pure true
        else pure (!again && premises.contains t.getAppFn.constName && t.getAppArgs.all fun a =>
          (a.find? (·.isLambda)).isNone && a.getUsedConstants.all fun c => injective.contains c || env.isProjectionFn c || (env.find? c).any (·.type.getForallBody.isSort)) do return []
    -- A relation on bits has the width of the value.
    if (`Rust.Ty).isPrefixOf e.getAppFn.constName && !([`Lib.uty, `Lib.ity].contains args[0]!.getAppFn.constName && args[i]!.getAppArgs[0]? == some args[0]!.appArg!) then return []
    -- A premise on lengths suits only the write-back of a borrow.
    let lengths ← bound.anyM fun x => (·.isAppOf `Lib.sameLen) <$> inferType x
    return (← subject args[i]!).filter (!lengths || ·.part == some `snd) |>.map ({ · with uses := (mkAppN e.getAppFn (args.eraseIdx! i)).getUsedConstants })

/-- The definitions that the clauses determine, each from ones determined before. `free` need none; `ours` are read through. -/
partial def determined (env : Environment) (free ours : Name → Bool) (cs : List Clause) (known : NameSet := {}) : NameSet :=
  let rec ok (seen : List Name) (n : Name) : Bool := known.contains n || seen.contains n ||
    if ours n then (env.find? n).all fun c => ((c.type :: (c.value? (allowOpaque := true)).toList).flatMap (·.getUsedConstants.toList) ++
      (if let .inductInfo i := c then i.ctors else [])).all (ok (n :: seen)) else free n
  let ready := cs.filter (·.uses.all (ok []))
  let new := ready.filter fun c => !known.contains c.model &&
    c.parts.all fun p => ready.any fun d => d.model == c.model && d.parts == c.parts && d.part == some p
  if new.isEmpty then known else determined env free ours cs (new.foldl (·.insert ·.model) known)

unsafe def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let mode :: args := args | return 2
  let mods := (if mode == "list" then args else args.tail).takeWhile (· != "--") |>.filter (· != "proved")
  let env ← importModules (mods.toArray.map fun m => { module := m.toName }) {}
  let modOf (n : Name) := ((env.getModuleIdxFor? n).map (env.header.moduleNames[·]!)).getD .anonymous
  let mentions (e : Expr) : IO (List (Name × String)) := do
    let ((_, s), _) ← (((consts e).run {}).run').toIO { fileName := "", fileMap := default, maxHeartbeats := 0, maxRecDepth := 100000 } { env }
    return s.toList
  if mode == "list" then
    let mut todo := (args.dropWhile (· != "--")).tail.map String.toName
    let mut seen : NameSet := {}
    while !todo.isEmpty do
      let n := todo.head!; todo := todo.tail
      if seen.contains n then continue
      seen := seen.insert n
      let probe := (`Probe).isPrefixOf (modOf n)
      unless probe || modOf n == `Aeneas do continue
      let some ci := env.find? n | throw (.userError s!"unknown {n}")
      for e in ci.type :: ci.value?.toList do
        for (m, key) in ← mentions e do
          todo := m :: todo
          if probe && ci matches .defnInfo _ && !(`Probe).isPrefixOf (modOf m) then IO.println key
      if let .inductInfo i := ci then todo := i.ctors ++ todo
    for (m, data) in env.header.moduleNames.zip env.header.moduleData do
      if m == `Aeneas then
        for ci in data.constants do
          if ci matches .defnInfo _ && !seen.contains ci.name && (declRangeExt.find? env ci.name).isSome then
            IO.println s!"unreached {ci.name}"
    return 0
  let tested := Std.HashSet.ofArray (← IO.FS.lines ((mode : System.FilePath).withExtension "tested"))
  let listed := (← IO.FS.lines mode).toList.flatMap fun l => (l.splitOn "#").head!.splitOn " "
  let allowed (key : String) := listed.any fun w => w == key || w.endsWith "*" && key.startsWith (w.dropEnd 1)
  let mut stated : List Clause := []
  let mut bad : Std.HashMap String Name := {}
  let all := env.header.moduleNames.zip env.header.moduleData
  for (m, data) in all do
    if (`Sylvanite.TCB.Lib).isPrefixOf m then
      for ci in data.constants do
        if ci matches .thmInfo _ && ci.name.getRoot == `Lib && (declRangeExt.find? env ci.name).isSome then
          stated := stated ++ (← (clauses ci.type).run'.toIO { fileName := "", fileMap := default, maxHeartbeats := 0 } { env }).1
  -- Types, their constructors, recursors and fields, proofs and decisions of propositions have no other meaning.
  let free (n : Name) := !(`Aeneas).isPrefixOf (modOf n) || words.contains n || env.isProjectionFn n || isAuxRecursor env n || (env.find? n).all fun c =>
    !c matches .defnInfo _ | .opaqueInfo _ | .axiomInfo _ || c.type.getForallBody.isSort || [``Decidable, ``DecidableEq, ``DecidableRel, ``DecidableLE, ``DecidableLT].contains c.type.getForallBody.getAppFn.constName
  let proved := determined env free ((`Sylvanite).isPrefixOf <| modOf ·) stated
  for (m, data) in all do
    unless args.head!.toName.isPrefixOf m do continue
    for ci in data.constants do
      let .defnInfo d := ci | continue
      -- Lean's own auxiliary definitions for a type.
      if ci.isUnsafe || ci.isPartial || isAuxRecursor env d.name || isNoConfusion env d.name then continue
      if [`noConfusionType, `brecOn, `below, `ctorIdx, `toCtorIdx, `ctorElim, `ctorElimType, `_sizeOf_1, `_sizeOf_inst, `elim, `_flat_ctor].any
        (fun s => d.name.components.contains s) && (declRangeExt.find? env d.name).isNone then continue
      for (n, key) in ← mentions d.value do
        if [args.head!.toName, `Sylvanite.Gen, `Sylvanite.TCB.Model, `Sylvanite.TCB.Ct.Prim].any (·.isPrefixOf (modOf n)) then continue
        unless tested.contains key || allowed key do bad := bad.insert s!"not tested: {key}" d.name
        if args.contains "proved" && !free n && !allowed key && !proved.contains n then
          bad := bad.insert s!"no theorem under Sylvanite.TCB.Lib determines {n}" d.name
  for (n, u) in bad.toList do IO.println s!"{n} (used by {u})"
  unless bad.isEmpty do
    IO.println "To use a model of the Aeneas library: add a probe to tools/models/slices.rs or ints.py, run tools/models/run.py, and state the model's meaning in lean/Sylvanite/TCB/Lib."
  return if bad.isEmpty then 0 else 1
