import NistP.Machine.Compiled
import NistP.Kernel.Replay
import NistP.Kernel.Parts
import NistP.Kernel.Built
/-!
# Certificates of generated routines, in the kernel (not trusted)

A module `M` with long evaluations is split (`tools-kernel/intree.py`): `MData` has the definitions, `MPlan` runs `ahead M`, which plans the
evaluations that the theorems of `M` ask for, `Mx0`, `Mx1`, .. prove the parts, and in `M` the tactic `cert_decide` finds the proofs.
`valued` writes out data that the kernel cannot compute.
-/
namespace NistP.Kernel
open Isa.Kernel
open Lean Meta Elab

/-- Unfolds a definition as it stands: the comparison of its copies for the kernel would evaluate both. -/
unsafe def openHandler : Handler := fun prove g e => do
  let some (_, _, v) := (← instantiateMVars (← g.getType)).eq? | return false
  let some e' ← unfoldDefinition? e (ignoreTransparency := true) | return false
  let e' ← letsAsCalls e'.headBeta
  let h ← mkFreshExprMVar (← mkEq e' v)
  prove h.mvarId!
  g.assign (← mkEqTrans (← addThm (← mkEq e e') (← mkEqRefl e)) h)
  return true

/-- A fold with such a function goes step by step. -/
unsafe def foldHandler (fs : List Name) : Handler := fun prove g e => do
  unless e.getAppNumArgs == 5 && (e.getArg! 2).getAppFn.constName?.any fs.contains do return false
  let some (ty, _, v) := (← instantiateMVars (← g.getType)).eq? | return false
  let some eqn ← getUnfoldEqnFor? ``List.foldl (nonRec := true) | return false
  let (o, cost) ← costOf ty e
  withOptions (kernel.budget.set · (max 400 (min 4000 (cost / 25)))) <| longLoop prove g ty e v o eqn

/-- The body of a function that is being made comes first. -/
unsafe def bodyHandler : Handler := fun prove g e => do
  let #[n, body, outs] := e.getAppArgs | return false
  unless body.isAppOf ``Isa.Sym.Bld.body do return false
  let some (ty, _, v) := (← instantiateMVars (← g.getType)).eq? | return false
  if (← costOf ty e).2 < 20000 then return false
  let some made ← unfoldDefinition? body (ignoreTransparency := true) | return false
  let h ← mkFreshExprMVar (← mkEq (mkApp3 e.getAppFn n made outs) v)
  firstArg prove h.mvarId! ty v made (.lam `x (← inferType body) (mkApp3 e.getAppFn n (.bvar 0) outs) .default)
  g.assign (← mkEqTrans (← addThm (← mkEq e (mkApp3 e.getAppFn n made outs)) (← mkEqRefl e)) h)
  return true

/-- Checks that a plan leaves whole, though they are somewhat longer than a piece. -/
unsafe def leftWhole : Handler := fun _ g e => do
  let some (whole, leave) ← planning.get | return false
  let (ty, _, v) ← closedEq g
  let (o, cost) ← costOf ty e
  if cost < 200000 || cost > 3 * whole then return false
  leaveEq leave g ty e v o cost

/-- The residues of the stack pointer one by one. -/
unsafe def armResidues : Handler := fun prove g e => do
  let args := e.getAppArgs
  let some (ty, _, v) := (← instantiateMVars (← g.getType)).eq? | return false
  unless args.size == 7 do return false
  let n : Nat := unsafeCast (← evalObj (mkConst ``Nat) args[6]!)
  if n == 0 then return false
  let some #[_, eqn] ← getEqnsFor? `Isa.A64.checkFrom | return false
  let step := mkAppN (mkConst eqn) (args.set! 6 (mkRawNatLit (n - 1)))
  let some (_, _, r) := (← inferType step).eq? | return false
  let h ← mkFreshExprMVar (← mkEq r v)
  prove h.mvarId!
  let count ← byRfl args[6]! (mkRawNatLit n)
  let at' := Lean.Expr.lam `x (mkConst ``Nat) (mkAppN e.getAppFn (args.set! 6 (.bvar 0))) .default
  g.assign (← mkEqTrans (← mkCongrArg at' count) (← mkEqTrans (← addThm (mkApp3 (mkConst ``Eq [1]) ty (at'.beta #[mkRawNatLit n]) r) step) h))
  return true

initialize
  forRunning.set (·.setBool `debug.skipKernelTC true)      -- for what is only run
  handlers.modify (·.insert `Isa.A64.checkFrom (unsafe armResidues))
  for f in [`NistP.Arith.Lanes.lift, `NistP.Arith.Lanes.liftWith, `NistP.Cert.Inv.Neon.Part.lifted] do handlers.modify (·.insert f (unsafe openHandler))
  handlers.modify (·.insert ``Isa.Fn.mk (unsafe bodyHandler))
  handlers.modify (·.insert ``List.foldl (unsafe foldHandler [`NistP.Arith.Lanes.step]))

unsafe def certify (t : Lean.Expr) : M Lean.Expr := do
  unfolded.set {}
  if let some (_, l, r) := t.eq? then if l.isAppOf ``iter then alignConsts r
  if let some p ← (← wholes.get).findSomeM? (· t) then return p
  let g ← mkFreshExprMVar t
  kernelDecide g.mvarId!
  instantiateMVars g

initialize asked : IO.Ref (Option (Array Lean.Expr)) ← IO.mkRef none
initialize plans : IO.Ref (Option (Std.HashMap Lean.Expr Name)) ← IO.mkRef none

initialize refused : IO.Ref Bool ← IO.mkRef false

def planName (m : Name) (k : Nat) : Name := m ++ `ahead ++ .mkSimple s!"c{k}"

def planNames (m : Name) : CoreM (Array Name) := do
  let env ← getEnv
  return ((List.range 100000).map (planName m)).takeWhile (fun x => env.contains (x ++ `of)) |>.toArray

def planned? (t : Lean.Expr) : MetaM (Option Lean.Expr) := do
  if (← plans.get).isNone then
    let mut known := {}
    for x in ← planNames (← getMainModule) do known := known.insert (← getConstInfo (x ++ `of)).type.getForallBody x
    plans.set (some known)
  let some x := (← plans.get).get!.get? t | return none
  forallTelescope (← getConstInfo (x ++ `of)).type fun hs _ => do
    return mkAppN (mkConst (x ++ `of)) (← hs.mapM fun h => return mkConst ((← inferType h).constName! ++ `holds))

/-- No other reading of `cert_decide` is tried when this one fails. -/
elab "kernel_cert" : tactic => do
  noAsync
  tryCatchRuntimeEx (handler := fun e => do if ← refused.swap false then throw e else logException e; throwAbortTactic) <| withOptions (maxRecDepth.set · 1000000) <|
  withTheReader Core.Context ({ · with maxHeartbeats := 0, maxRecDepth := 1000000 }) <| Tactic.liftMetaFinishingTactic fun g => do
    let p ← instantiateMVars (← g.getType)
    if p.hasFVar || p.hasMVar then throwError "not closed{indentExpr p}"
    let d ← instantiateMVars (← withAtLeastTransparency .default (mkDecide p))
    let t ← mkEq d (mkConst ``true)
    let h ← match ← asked.get with
      | some l => asked.set (l.push t); mkSorry t false
      | none => do
        match ← planned? t with
        | some h => pure h
        | none => M.run do
          unless ← unsafe holds d do refused.set true; throwError "the check fails{indentExpr p}"
          addThm t (← unsafe certify t)
    g.assign (mkApp3 (mkConst ``of_decide_eq_true) p d.appArg! h)
@[no_fallback] macro_rules | `(tactic| cert_decide) => `(tactic| kernel_cert)

/-- Plans the evaluations that the module asks for and that speak of what is defined here.  The theorems of the modules after `after` are read first. -/
elab "ahead " m:ident &" after " before:ident* : command => do
  let m := m.getId
  let mut root := System.FilePath.mk (← getFileName)
  for _ in (← getMainModule).components do root := root.parent.getD "."
  let mut env := (← getEnv).setMainModule `_ahead
  for a in before.map (·.getId) |>.push m do
    let file := (modToFilePath root a "lean").toString
    let input := Parser.mkInputContext (← IO.FS.readFile file) file
    let (_, state, _) ← Parser.parseHeader input
    asked.set (some #[])
    let s ← IO.processCommands input state (Command.mkState env {} (← getOptions))
    for x in s.commandState.messages.toList do if x.severity == .error then logInfo m!"not read: {a}: {x.pos}: {x.data}"
    env := s.commandState.env
  let l := (← asked.get).get!
  asked.set none
  Command.liftTermElabM <| withOptions (maxRecDepth.set · 1000000) <| roomy do
    let env ← getEnv
    let x := m ++ `ahead
    let parts ← IO.mkRef (#[] : Array Nat)
    closedParts.set true
    handlers.modify (·.insert `NistP.Sep.check (unsafe leftWhole))
    planning.set <| some (kernel.whole.get (← getOptions), fun type cost => do
      let name := left x (← parts.get).size
      addDecl <| .defnDecl { name, levelParams := [], type := mkSort 0, value := type, hints := .abbrev, safety := .safe }
      parts.modify (·.push cost)
      withLCtx {} {} (mkFreshExprSyntheticOpaqueMVar (mkConst name)))
    let mut k := 0
    for t in l.toList.eraseDups do
      unless t.getUsedConstants.all env.contains do logInfo m!"not planned: {t.getUsedConstants.filter (!env.contains ·)}"; continue
      let t0 ← IO.monoMsNow
      let (o, _) ← M.run (unsafe costOf (mkConst ``Bool) t.appFn!.appArg!)
      unless unsafe (unsafeCast o : Bool) do continue
      let p ← instantiateMVars (← M.run (unsafe certify t))
      if kernel.progress.get (← getOptions) then IO.eprintln s!"planned {k} in {(← IO.monoMsNow) - t0} ms: {t.getUsedConstants}"
      let hs := (← getMVars p).map mkMVar
      addDecl <| .thmDecl { name := planName m k ++ `of, levelParams := [], type := ← mkForallFVars hs t, value := ← mkLambdaFVars hs p }
      k := k + 1
    let costs ← parts.get
    discard <| addPlain (x ++ `costs) (toTypeExpr (List Nat)) (toExpr costs.toList)
    logInfo m!"{m}: {costs.size} parts, effort {costs.foldl (· + ·) 0 / 1000} thousand, the longest {costs.foldl max 0 / 1000}"

/-- Share `i` of `n` of the parts that `ahead m` has left. -/
elab "share_ahead " m:ident i:num n:num : command => Command.liftTermElabM <| withOptions (maxRecDepth.set · 1000000) <| roomy do
  noAsync
  for (s, k) in (shares (← costs (m.getId ++ `ahead)) n.getNat).zipIdx do
    unless s == i.getNat do continue
    let x := left (m.getId ++ `ahead) k
    let t := (← getConstInfoDefn x).value
    let p ← withOptions (kernel.piece.set · 40) <| M.run (unsafe certify t)
    addDecl <| .thmDecl { name := x ++ `holds, levelParams := [], type := mkConst x, value := p }

/-- The kernel cannot evaluate it: an opaque constant, well-founded recursion or hash maps lie below. -/
partial def closedTo (memo : IO.Ref (NameMap Bool)) (c : Name) : MetaM Bool := do
  if let some b := (← memo.get).find? c then return b
  memo.modify (·.insert c false)
  let env ← getEnv
  let r ← match env.find? c with
    | some (.opaqueInfo _) => pure !(c == ``String.Internal.append || c.toString.startsWith "panic")
    | some (.defnInfo d) =>
      if ← isProp d.type <||> forallTelescopeReducing d.type fun _ r => return r.isSort then pure false
      else if Isa.Kernelize.primitive.contains c || [``Nat.repr, ``panic, ``panicCore, ``mkPanicMessageWithDecl, ``dbgTrace].contains c || env.contains (c ++ `search) then pure false
      else if env.contains (c ++ `k_eq) then closedTo memo (c ++ `k)
      else if (ruleExt.getState env).contains c || (← handlers.get).contains c then pure false
      else if (`Std.DHashMap).isPrefixOf c || d.value.getUsedConstants.any (fun x => x == ``WellFounded.fix || x == ``WellFounded.Nat.fix) then pure true
      else d.value.getUsedConstants.anyM (closedTo memo)
    | _ => pure false
  memo.modify (·.insert c r)
  return r

initialize closedMemo : IO.Ref (NameMap Bool) ← IO.mkRef {}

/-- `valued x := e`: if the kernel cannot compute the datum `e` (with `!`: in any case), `x` is its value, written out, and compiled code runs `e`.
Proofs check all that they use of `x`. -/
syntax (name := valuedCmd) (docComment)? ("valued " <|> "valued! ") ident (" : " term)? " := " term : command
@[command_elab valuedCmd] def elabValued : Command.CommandElab := fun stx => do
  let (x, e, always) : Ident × Term × Bool := (⟨stx[2]⟩, ⟨stx[5]⟩, stx[1].reprint.any (·.contains '!'))
  let doc : Option (TSyntax ``Parser.Command.docComment) := stx[0].getOptional?.map (⟨·⟩)
  let t : Option Term := if stx[3].isNone then none else some ⟨stx[3][1]⟩
  let define (x : Ident) : Command.CommandElabM Unit := do Command.elabCommand (← `($[$doc:docComment]? def $x $[: $t]? := $e))
  let env ← getEnv
  let name := (← getCurrNamespace) ++ x.getId
  define (mkIdent (x.getId ++ `search))
  let d ← getConstInfoDefn (name ++ `search)
  if ← Command.liftTermElabM (isData d.type <&&> (pure always <||> d.value.getUsedConstants.anyM (closedTo closedMemo ·))) then
    try Command.liftTermElabM <| roomy <| M.run do
      let o ← unsafe evalObj d.type (mkConst d.name)
      let v ← unsafe plain d.type o
      addDecl <| .defnDecl { name, levelParams := [], type := d.type, value := v, hints := .abbrev, safety := .safe }
      setImplementedBy name d.name
    catch ex => if always then throw ex else setEnv env; define x      -- what uses it is written out
  else setEnv env; define x

/-! ## Commands that define and prove -/

initialize putAside : SimplePersistentEnvExtension (Name × Name × Syntax) (Array (Name × Name × Syntax)) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := Array.flatten }
initialize keeping : IO.Ref (Option Name) ← IO.mkRef none

def keepTheorem : Command.CommandElab := fun stx => do
  let some k ← keeping.get | throwUnsupportedSyntax
  unless stx[1].isOfKind ``Parser.Command.theorem do throwUnsupportedSyntax
  let ns ← getCurrNamespace
  modifyEnv (putAside.addEntry · (k, ns, stx))

/-- The definitions of the command; its theorems are kept under the name `k`. -/
elab "defining " k:ident " in " c:command : command => do
  keeping.set k.getId
  try Command.withScope (fun s => { s with opts := Isa.Sym.extract.phase.set s.opts 1 }) (Command.elabCommand c) finally keeping.set none

/-- The theorems that were kept. -/
elab "proving " k:ident : command => do
  for (k', ns, stx) in putAside.getState (← getEnv) do
    if k' == k.getId then Command.withScope ({ · with currNamespace := ns }) (Command.elabCommand stx)

attribute [command_elab Lean.Parser.Command.declaration] keepTheorem

end NistP.Kernel
