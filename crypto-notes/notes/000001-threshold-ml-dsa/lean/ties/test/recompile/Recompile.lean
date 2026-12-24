module
import Lean
import all Lean.Environment
import all Lean.Compiler.CSimpAttr
import all Lean.Compiler.ClosedTermCache
import all Lean.Compiler.LCNF.MonoTypes
import all Lean.Compiler.LCNF.ToImpureType
import all Lean.Compiler.LCNF.EmitC
import all Lean.Compiler.LCNF.EmitUtil
import all Lean.Compiler.LCNF.ToDecl
import all Lean.Compiler.LCNF.Main
import all Lean.Compiler.LCNF.Passes
import all Lean.Compiler.LCNF.PhaseExt
import all Lean.Compiler.LCNF.Specialize
import all Lean.Compiler.LCNF.SpecInfo
import all Lean.Compiler.LCNF.SplitSCC
import all Lean.Compiler.LCNF.ElimDeadBranches
import all Lean.Compiler.NoncomputableAttr
import all Lean.Class
import all Lean.Util.CollectAxioms

/-! recompile TOP OUT: loads the objects of the module TOP, drops the code that was stored with each module outside Lean's
own library, compiles again from the kernel's terms all that main reaches, and writes C into the folder OUT. README.md tells the rest.
The lines that begin with --#cut are filled in by cut.py. -/
open Lean Compiler LCNF

def isCore (m : Name) : Bool := m.getRoot ∈ [`Init, `Std, `Lean, `Lake]

unsafe def mapImported {α β σ} (ext : PersistentEnvExtension α β σ) (env : Environment) (f : Nat → Array α → Array α) : Environment :=
  let g (exts : Array EnvExtensionState) := ext.toEnvExtension.modifyStateImpl exts fun s =>
    { s with importedEntries := s.importedEntries.mapIdx f }
  let h (k : Kernel.Environment) : Kernel.Environment := { k with extensions := g k.extensions, irBaseExts := g k.irBaseExts }
  { env with base.private := h env.base.private, checked := .pure (h env.checked.get) }

unsafe def wipe {α β σ} (ext : PersistentEnvExtension α β σ) (env : Environment) : Environment :=
  let names := env.header.moduleNames
  mapImported ext env fun i a => if isCore names[i]! then a else #[]

def ours (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i => !isCore env.header.moduleNames[i.toNat]!
  | none => true

/-- A rule f (g xs) = x, or f (g xs) = a literal, read from a theorem. -/
structure Rule where
  f : Name
  g : Name
  arg : Option Nat
  lit : UInt64 := 0

structure Cfg where
  rules : Array Rule := #[]
  /-- The types whose values only the trusted functions build or take apart. -/
  sealed : NameSet := {}
  trusted : NameSet := {}
  inlineSmall : Nat := 40
  inlineSource : Nat := 30
  inlineGrown : Nat := 600
  noInline : NameSet := {}
  inlined : NameSet := {}
  plain : NameSet := {}
  show' : NameSet := {}

structure St where
  done : NameSet := {}
  stubs : Array (Name × String) := #[]
  source : Std.HashMap Name Nat := {}
  count : Nat := 0
  /-- The definitions that run in another form with no proof that it is equal. -/
  swapped : NameSet := {}

abbrev M := ReaderT Cfg (StateRefT St CoreM)

/-- Whether the value of this type is a function into bytes, which is kept as a value and not given further parameters. -/
def byteFn (type : Expr) : MetaM Bool := do
  let t ← Meta.whnfD type
  let .forallE _ d b _ := t | return false
  if b.hasLooseBVars then return false
  let d ← Meta.whnfD d
  unless d.isConstOf ``Nat || d.isAppOf ``Fin do return false
  let b ← Meta.whnfD b
  unless b.isAppOfArity ``Fin 1 do return false
  let some n ← Meta.evalNat b.appArg! |>.run | return false
  return n == 256

/-- The argument of never is not compiled, since the program stops before it. -/
def dropNever (e : Expr) : CoreM Expr :=
  Core.transform e fun e => do
    if e.isAppOfArity `Replay.never 2 then
      return .done (mkApp (mkConst `Replay.neverNow e.getAppFn.constLevels!) (e.getArg! 0))
    return .continue

/-- Lean's toDecl, but for dropNever and for functions into bytes, which keep the parameters that they are written with. -/
def toDecl' (declName : Name) : CompilerM (Decl .pure) := do
--#cut lean/Lean/Compiler/LCNF/ToDecl 132 134
  if (getExternAttrData? env declName).isSome || hasInitAttr env declName then toDecl declName else
--#cut lean/Lean/Compiler/LCNF/ToDecl 157 157
    let keep ← Meta.MetaM.run' <| Meta.lambdaTelescope value fun _ body => do
      if declName == `Replay.probeQuad then return true else byteFn (← Meta.inferType body)
    let inlineAttr? := if keep then some .noinline else getInlineAttribute? env declName
--#cut lean/Lean/Compiler/LCNF/ToDecl 158 159
--#cut lean/Lean/Compiler/LCNF/ToDecl 160 160 ← => ← if keep then pure value else
--#cut lean/Lean/Compiler/LCNF/ToDecl 161 161
      let value ← dropNever value
--#cut lean/Lean/Compiler/LCNF/ToDecl 162 173
    if keep then pure decl else decl.etaExpand

/-- The type with no binder marked as an instance, so that the body is specialized where it stands. -/
partial def plainBinders (plain : NameSet) : Expr → Expr
  | .forallE n d b bi => .forallE n d (plainBinders plain b) (if plain.contains (d.getAppFn.constName?.getD .anonymous) then .default else bi)
  | e => e

/-- A declaration with no code: it stops the program if the run reaches it. -/
def stubOf (declName : Name) : CompilerM (Decl .pure) := do
  let info ← getConstInfo declName
  let type ← Meta.MetaM.run' (toLCNFType info.type)
  let msg ← mkLetDecl `msg (mkConst ``String) (.lit (.str s!"no code for {declName}"))
  let r ← mkLetDecl `r type (.const `Replay.stop [] #[.type type, .fvar msg.fvarId])
  Decl.etaExpand { name := declName, params := #[], type, value := .code (.let msg (.let r (.return r.fvarId))),
                   levelParams := info.levelParams, safe := false, inlineAttr? := some .noinline }

partial def peepCode (rules : Array Rule) (code : Code .pure) : CompilerM (Code .pure) := do
  match code with
  | .let decl k =>
    let mut decl := decl
    if let .const ``System.Platform.numBits _ #[] := decl.value then decl ← decl.updateValue (.lit (.nat 64))
    if let .const f _ #[.fvar x] := decl.value then
      if rules.any (·.f == f) then
        if let some d ← findLetDecl? (pu := .pure) x then
          match d.value with
          | .const g _ args =>
            if let some r := rules.find? fun r => r.f == f && r.g == g then
              match r.arg with
              | some i => if let .fvar y := args[i]! then decl ← decl.updateValue (.fvar y #[])
              | none => decl ← decl.updateValue (.lit (.uint64 r.lit))
          | .lit (.nat n) =>
            if f == `Replay.lo then decl ← decl.updateValue (.lit (.uint64 (UInt64.ofNat n)))
            else if f == `Replay.hi then decl ← decl.updateValue (.lit (.uint64 (UInt64.ofNat (n >>> 64))))
          | _ => pure ()
    return code.updateLet! decl (← peepCode rules k)
  | .fun decl k | .jp decl k =>
    let decl ← decl.updateValue (← peepCode rules decl.value)
    return code.updateFun! decl (← peepCode rules k)
  | .cases cs =>
    let alts ← cs.alts.mapM fun alt => return alt.updateCode (← peepCode rules alt.getCode)
    return code.updateAlts! alts
  | _ => return code

def peepPass (rules : Array Rule) (phase : Phase) : Pass where
  phase := phase
  phaseOut := phase
  name := `peep
  run decls := Phase.withPurityCheck phase .pure fun h => do
    let decls : Array (Decl .pure) := h ▸ decls
    let decls ← decls.mapM fun d => do
      let mut d := d
      for _ in [0:3] do
        d := { d with value := ← d.value.mapCodeM (peepCode rules) }
        d ← d.simp {}
      return d
    return h.symm ▸ decls

def isLoopBody : Name → Bool
  | .str (.str _ s) "body" => (s.splitOn "_loop").length > 1
  | _ => false

def markInline (cfg : Cfg) (source : Std.HashMap Name Nat) : Pass where
  phase := .base
  phaseOut := .base
  name := `markInline
  run decls := decls.mapM fun d => do
    if d.inlineAttr?.isSome || d.recursive || d.params.isEmpty || cfg.noInline.contains d.name then return d
    let .code _ := d.value | return d
    if ← Meta.isInstance d.name then return d
    let n := d.size
    if isLoopBody d.name || cfg.inlined.contains d.name || n ≤ cfg.inlineSmall || (n ≤ cfg.inlineGrown && (source[d.name]?.getD 1000) ≤ cfg.inlineSource) then
      return { d with inlineAttr? := some .inline }
    return d

/-- The passes, less two, with no checks between them. -/
def kept (passes : Array Pass) : Array Pass :=
  passes.filterMap fun p =>
    if p.name ∈ [`checkTemplateVisibility, `inferVisibility] then none else some { p with shouldAlwaysRunCheck := false }

open PassManager.run in
def runPasses (cfg : Cfg) (source : Std.HashMap Name Nat) (decls : Array (Decl .pure)) : CompilerM Unit := do
  let shown := decls.any (cfg.show'.contains ·.name)
  let m := builtinPassManager
  let manager : PassManager := {
    basePasses := kept m.basePasses |>.flatMap fun p =>
      if p.name == `saveBase then #[peepPass cfg.rules .base, markInline cfg source, p] else #[p]
    monoPasses := kept m.monoPasses |>.flatMap fun p => if p.name == `simp then #[p, peepPass cfg.rules .mono] else #[p]
    monoPassesNoLambda := kept m.monoPassesNoLambda
    impurePasses := kept m.impurePasses }
  let isCheckEnabled := false
--#cut lean/Lean/Compiler/LCNF/Main 191 191
--#cut lean/Lean/Compiler/LCNF/Main 194 195
  if shown then for d in decls do IO.eprintln (← ppDecl' d .mono)
--#cut lean/Lean/Compiler/LCNF/Main 196 200
--#cut lean/Lean/Compiler/LCNF/Main 201 201 let decls ← => discard <|

def constsOf (decls : Array (Decl .pure)) : CompilerM (Array Name × Array Name) := do
  let r ← IO.mkRef (#[] : Array Name)
  let t ← IO.mkRef (#[] : Array Name)
  for d in decls do
    d.value.forCodeM fun code => code.forM fun c => do
      match c with
      | .let { value := .const n .., .. } _ => r.modify (·.push n)
      | .let { value := .proj n .., .. } _ => t.modify (·.push n)
      | .cases cs => t.modify (·.push cs.typeName)
      | _ => pure ()
  return (← r.get, ← t.get)

def groupOf (env : Environment) (n : Name) : Array Name :=
  let all := match env.find? (mkUnsafeRecName n) <|> env.find? n with
    | some (.defnInfo v) => v.all
    | some (.opaqueInfo v) => v.all
    | _ => [n]
  let all := all.map fun x => (isUnsafeRecName? x).getD x
  if all.contains n then all.toArray else #[n]

partial def compileRec (n : Name) (path : List Name) : M Unit := do
  let env ← getEnv
  if ours env n && (getImplementedBy? env n).isSome then modify fun s => { s with swapped := s.swapped.insert n }
  let n := (getImplementedBy? env n).getD n
  if (← get).done.contains n || !ours env n then return
  match env.find? n with
  | some (.ctorInfo _) | some (.recInfo _) | some (.quotInfo _) | some (.inductInfo _) | none => return
  | _ => pure ()
  let group := groupOf env n
  modify fun s => { s with done := group.foldl (·.insert ·) s.done }
  let cfg ← read
  let hasValue (x : Name) := ((env.find? x).bind (·.value? (allowOpaque := true))).isSome || isExtern env x
  let act : M Unit := fun cfg ref => CompilerM.run <| withAtLeastMaxRecDepth 1000000 do
    let mut decls := #[]
    for x in group do
      let saved ← Core.saveState
      let d ← try
          unless hasValue x do throwError "no value"
          let d ← toDecl' x
          pure { d with type := plainBinders cfg.plain d.type }
        catch e =>
          saved.restore
          let msg ← e.toMessageData.toString
          ref.modify fun s => { s with stubs := s.stubs.push (x, s!"{msg.take 160} <- {path.take 4}") }
          stubOf x
      decls := decls.push d
    let (cs, ts) ← constsOf decls
    unless group.any cfg.trusted.contains do
      for t in ts do if cfg.sealed.contains t then throwError "{n} takes apart a value of the sealed type {t}, path {path.take 6}"
      for c in cs do
        if let some (.ctorInfo v) := env.find? c then
          if cfg.sealed.contains v.induct then throwError "{n} builds a value of the sealed type {v.induct}, path {path.take 6}"
    for c in cs do compileRec c (n :: path) cfg ref
    for d in decls do ref.modify fun s => { s with source := s.source.insert d.name d.size, count := s.count + 1 }
    let t0 ← IO.monoMsNow
    try runPasses cfg (← ref.get).source decls
    catch e => throwError "compiling {n}: {e.toMessageData}"
    let t := (← IO.monoMsNow) - t0
    if t > 3000 then IO.eprintln s!"slow {n} {t} ms"
  act cfg (← StateRefT'.get' )
where StateRefT'.get' : M (ST.Ref IO.RealWorld St) := fun _ ref => pure ref

/-- The structures that stand for Rust's traits: each field gives a Result, or is such a structure. -/
def traits (env : Environment) : MetaM (Array Name) := do
  let mut found : NameSet := {}
  let mut out := #[]
  for m in env.header.moduleNames, d in env.header.moduleData do
    unless m.getRoot ∈ [`Aeneas, `Rust] do continue
    let mut todo := d.constants.filterMap fun | .inductInfo v => if isStructure env v.name && !isClass env v.name && v.numParams > 0 then some v else none | _ => none
    for _ in [0:6] do
      let mut rest := #[]
      for v in todo do
        let .ctorInfo c ← getConstInfo v.ctors.head! | continue
        let ok ← Meta.forallTelescope c.type fun xs _ => do
          if xs.size == c.numParams then return false
          xs[c.numParams...*].toArray.allM fun x => do
            Meta.forallTelescope (← Meta.inferType x) fun _ b => do
              let some h := b.getAppFn.constName? | return false
              return h == `Aeneas.Std.Result || found.contains h
        if ok then found := found.insert v.name; out := out.push v.name else rest := rest.push v
      todo := rest
  return out

def readRule (thm : Name) : MetaM Rule := do
  let info ← getConstInfo thm
  unless info matches .thmInfo _ do throwError "{thm} is no theorem"
  Meta.forallTelescope info.type fun xs b => do
    let some (_, l, r) := b.eq? | throwError "{thm} is no equation"
    let .app (.const f _) a := l | throwError "{thm}: left side"
    let .const g _ := a.getAppFn | throwError "{thm}: inner call"
    unless a.getAppArgs == xs do throwError "{thm}: arguments"
    if let some i := xs.idxOf? r then return { f, g, arg := some i }
    let some n := r.nat? <|> (r.isAppOfArity ``OfNat.ofNat 3 |> fun b => if b then (r.getArg! 1).rawNatLit? else none) | throwError "{thm}: right side"
    return { f, g, arg := none, lit := UInt64.ofNat n }

def namesIn (env : Environment) (list : Name) : Array Name := Id.run do
  let some v := (env.find? list).bind (·.value?) | return #[]
  let mut out := #[]
  let mut e := v
  while e.isAppOfArity ``List.cons 3 do
    if let .lit (.strVal s) := e.getArg! 1 then out := out.push s.toName
    e := e.getArg! 2
  return out

unsafe def remap {α} (ext : MapDeclarationExtension α) (f : Name → α → CoreM α) : CoreM Unit := do
  let env ← getEnv
  let mut new : Array (Array (Name × α)) := #[]
  for i in [0:env.header.moduleNames.size] do
    let a := ext.toPersistentEnvExtension.getModuleEntries env i
    new := new.push (← if isCore env.header.moduleNames[i]! || env.header.moduleNames[i]!.getRoot == `Mathlib then pure a else a.mapM fun (n, v) => return (n, ← f n v))
  modifyEnv fun env => mapImported ext.toPersistentEnvExtension env fun i _ => new[i]!

unsafe def work (out : String) (shown : List String) : CoreM Unit := do
  let env ← getEnv
  -- Result's carrier is an object of its own, not the function that its one field holds.
  let co := `Aeneas.Data.Coinductive.CoInd
  remap trivialStructureInfoExt fun n v => pure (if n == co then none else v)
  remap impureTrivialStructureInfoExt fun n v => pure (if n == co then none else v)
  remap monoTypeExt fun n _ => do toMonoType (← getOtherDeclBaseType n [])
  let ts ← (traits env).run'
  IO.eprintln s!"traits {ts.size}"
  -- The classes of outside calls are passed as values, so that no function is specialized on them.
  let plain := namesIn env `Replay.plainClasses ++ env.header.moduleData.flatMap fun d =>
    d.constNames.filter fun n => n matches .str _ "Ext" && isClass env n && ours env n
  modifyEnv fun env => classExtension.modifyState env fun s =>
    let s := ts.foldl (fun s n => s.addEntry { name := n, outParams := #[], outLevelParams := #[] }) s
    plain.foldl (fun s n => { s with outParamMap := ⟨s.outParamMap.stage₁, s.outParamMap.map₁.erase n, s.outParamMap.map₂.erase n⟩ }) s
  -- A replacement that is itself implemented by a trusted function is replaced at once.
  let given := (CSimp.ext.getState env).map.fold (fun a _ e => if ours env e.thmName then a.push e else a) #[]
  modifyEnv fun env => CSimp.ext.modifyState env fun s =>
    { s with map := s.map.fold (fun m k e => m.insert k { e with toDeclName := (getImplementedBy? env e.toDeclName).getD e.toDeclName }) s.map }
  let rules ← (namesIn env `Replay.rules).mapM fun n => (readRule n).run'
  let set (l : Name) : NameSet := (namesIn env l).foldl (·.insert ·) {}
  let cfg : Cfg := { rules, sealed := (namesIn env `Replay.sealedMore).foldl (·.insert ·) (set `Replay.sealed), trusted := set `Replay.trusted, noInline := set `Replay.noInline, plain := plain.foldl (·.insert ·) {}, inlined := set `Replay.inlined,
                     show' := shown.foldl (·.insert ·.toName) {} }
  -- A constant that is named as a twin must be out of the kernel's reach and lie beside its definition, since the compiler reads it as that definition.
  for d in env.header.moduleData do
    for c in d.constants do
      if let some base := isUnsafeRecName? c.name then
        unless (c.isUnsafe || c.isPartial) && env.getModuleIdxFor? base == env.getModuleIdxFor? c.name do throwError "{c.name} is no twin"
  let t0 ← IO.monoMsNow
  let (_, s) ← (do compileRec `Replay.stop []; compileRec `main [] : M Unit).run cfg |>.run {}
  IO.eprintln s!"compiled {s.count} declarations in {(← IO.monoMsNow) - t0} ms, {s.stubs.size} without code"
  -- Each replacement outside Lean's library, and each rule, must rest on the three standard axioms.
--#cut lean/LeanIR 94 97
  let env ← initExt exportedAxiomsExt env
  for thm in given.map (·.thmName) ++ namesIn env `Replay.rules do
    let more := (← withEnv env (collectAxioms thm)).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless more.isEmpty do throwError "{thm} rests on {more}"
  if let some n := s.done.toList.find? (hasInitAttr env) then throwError "an initializer sets {n}"
  let swapped := given.foldl (init := s.swapped) fun a e =>
    if (getImplementedBy? env e.toDeclName).any fun t => s.done.contains t || s.swapped.contains t || !ours env t then a.insert e.toDeclName else a
  let apart := swapped.toList ++ s.done.toList.filter fun n => isExtern env n || (env.find? n).any (·.isUnsafe)
  IO.FS.writeFile (out ++ "/trusted.txt") (String.join ((apart.map toString).mergeSort.map (· ++ "\n")))
  let opaques := s.done.toList.filter fun n => (env.find? n matches some (.opaqueInfo _)) && !isExtern env n && !env.contains (mkUnsafeRecName n)
  IO.FS.writeFile (out ++ "/opaque.txt") (String.join ((opaques.map toString).mergeSort.map (· ++ "\n")))
  let twins := s.done.toList.filter fun n => env.contains (mkUnsafeRecName n)
  IO.FS.writeFile (out ++ "/twins.txt") (String.join ((twins.map toString).mergeSort.map (· ++ "\n")))
  IO.eprintln s!"{given.size} proved replacements, {apart.length} trusted forms"
  let decls := #[`main]
--#cut lean/Lean/Compiler/LCNF/EmitC 1175 1175
  let used : NameSet := localDecls.foldl (·.insert ·.name) {}
  IO.FS.writeFile (out ++ "/stubs.txt") (String.join (s.stubs.toList.map fun (n, m) => s!"{if used.contains n then "linked" else "unused"} {n}: {m.replace "\n" " "}\n"))
  IO.FS.writeFile (out ++ "/compiled.txt") (String.join (s.done.toList.map fun n => s!"{n}\n"))
  -- Constants are formed when they are first read.
  modifyEnv fun env => localDecls.foldl (init := env) fun env d =>
    if d.params.isEmpty && !(d.value matches .extern _) && !hasInitAttr env d.name then
      closedTermCacheExt.modifyState env fun c => { c with constNames := c.constNames.insert d.name } else env
  let decls := localDecls.map (·.name)
--#cut lean/Lean/Compiler/LCNF/EmitC 1176 1178
  let modName := `Whole
  let part (main : EmitM Unit) : CoreM String := (do
--#cut lean/Lean/Compiler/LCNF/EmitC 1179 1184
  )
  IO.FS.writeFile (out ++ "/decls.c") (← part emitFnDecls)
  let h ← IO.FS.Handle.mk (out ++ "/fns.c") .write
  let n := 500
  for i in [0:(localDecls.size + n - 1) / n] do
    h.putStr (← part do
      for d in localDecls.extract (i * n) ((i + 1) * n) do
        emitLn "//@fn"
        emitDecl (← d.internalize (uniqueIdents := true)))
  IO.FS.writeFile (out ++ "/main.c") (← part do emitInitFn (phases := .all); emitMainFnIfNeeded)
  IO.eprintln s!"emitted {localDecls.size} functions"

public unsafe def main (args : List String) : IO UInt32 := do
  let top :: out :: shown := args | return 2
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Replay.Boxes }, { module := top.toName }] {} (loadExts := false) (leakEnv := true)
  let env := env.setMainModule `Whole
  let env := wipe baseExt env
  let env := wipe monoExt env
  let env := wipe impureSigExt env
  let env := wipe specExtension env
  let env := wipe Specialize.specCacheExt env
  let env := wipe UnreachableBranches.functionSummariesExt env
  let env := wipe IR.declMapExt env
  let env := wipe noncomputableExt env
--#cut lean/LeanIR 94 102
  let imports : Array Import := #[{ module := `Init }, { module := `Std }, { module := `Lean }]
  let env := { env with base.private.header.imports := imports, checked := .pure { env.checked.get with header.imports := imports } }
  let opts : Options := maxHeartbeats.set (maxRecDepth.set {} 1000000) 0 |> (Elab.async.set · false) |> (compiler.maxRecSpecialize.set · 512)
  try
    discard <| (work out shown).toIO { fileName := "recompile", fileMap := default, options := opts, maxHeartbeats := 0, maxRecDepth := 1000000 } { env }
    return 0
  catch e => IO.eprintln s!"error: {e}"; return 1
