import Lean
/-! Reductions loads the compiled claims and reads the definitions of the reductions that they name. It reports each place where such a
definition does what a fast program cannot do as written, unless the place is listed below, and each entry of the list without a use. It
then prints where these definitions stand ("at"). The test reads syntax: a search that is hidden in a recursion of its own passes. -/
open Lean

def uses (ci : ConstantInfo) (proofs : Bool) : Array Name :=
  ci.type.getUsedConstants ++ match ci with
    | .thmInfo v => if proofs then v.value.getUsedConstants else #[]
    | .defnInfo v => v.value.getUsedConstants
    | .opaqueInfo v => v.value.getUsedConstants
    | .inductInfo v => v.ctors.toArray
    | _ => #[]
def reach (env : Environment) (proofs : Bool) (start : Array Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := start
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    if let some ci := env.find? c then todo := todo ++ uses ci proofs
  return seen
def Lean.Name.last : Name → String | .str _ s => s | c => c.toString
/-- The definitions that c calls. -/
def calls (env : Environment) (c : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := #[c]
  while !todo.isEmpty do
    let c := todo.back!
    todo := todo.pop
    if seen.contains c then continue
    seen := seen.insert c
    if let some (.defnInfo v) := env.find? c then todo := todo ++ v.value.getUsedConstants
  return seen
def home (env : Environment) (c : Name) : Name := (env.getModuleIdxFor? c).elim .anonymous fun i => env.header.moduleNames[i.toNat]!
def ours (m : Name) : Bool := ![`Init, `Std, `Lean].contains m.getRoot
/-! The reductions are the definitions under the arguments of these statements that do not belong to the games. -/
def statements : List Name := [`MlDsa.Signer.Secure, `MlDsa.Signer.SecureQ, `MlDsa.Signer.SecureP, `MlDsa.Signer.Std.Secure, `MlDsa.Signer.Std.SecureQ,
  `MlDsa.Signer.Std.SecureP, `MlDsa.Signer.Std.Direct, `MlDsa.Signer.SecureC, `MlDsa.Target.Real.Tight]
def game : Array Name := #[`MlDsa.Signer.Secure, `MlDsa.Signer.SecureQ, `MlDsa.Signer.unfit, `MlDsa.Processor.Plays, `MlDsa.Processor.written,
  `Machine.x64, `Machine.a64, `MlDsa.Processor.resultsOn]
/-- Bounded tests for the propositions that the reductions of Signer and Leaky decide. Nothing under the tests is listed. -/
def tests : Array (Name × Name) := #[(`short, `MlDsa.Signer.Spec.Short), (`hint, `MlDsa.Signer.Spec.hintOk), (`name, `MlDsa.Signer.Seed),
  (`solves, `Problems.Sol.Ok)].map fun (t, p) => (`MlDsa.Signer.Decided ++ t, p)
/-- What is done, and where. -/
def listed : List (String × List Name) := [
  -- Tests that are bounded (tests above).
  ("decides MlDsa.Signer.Spec.Short", [`Signer.Spec.keygen, `Signer.Spec.signMu, `Signer.wrap, `Signer.Leaky.signMu, `Signer.Leaky.wrap]),
  ("decides MlDsa.Signer.Spec.hintOk", [`Signer.Spec.pass, `Signer.passOf, `Signer.hintPasses, `Signer.Leaky.pass]),
  ("decides = on Seed", [`Signer.wrap, `Signer.Leaky.wrap, `Signer.Lazy.wrap]),
  ("decides = on Name", [`Signer.Lazy.start, `Signer.Lazy.streams]),
  ("decides Problems.Sol.Ok", [`Signer.free, `Signer.Lazy.free]),
  -- Short strings, and oracles that are drawn at need.
  ("draws Rho", [`Signer.setUp, `Problems.xaLaw, `Orc.padLaw, `Signer.Lazy.start, `Signer.Lazy.reader]),
  ("draws Stream", [`Signer.Lazy.red]),
  ("draws Y", [`Signer.simStep, `Signer.hard, `Signer.Leaky.hard, `Signer.Lazy.serve, `Signer.Lazy.red, `Target.answer]),
  ("draws Str", [`Target.answer]),
  ("decides = on Key", [`Target.answer]),
  ("uses out", [`Signer.hard, `Signer.Leaky.hard, `Signer.Lazy.red]),
  ("uses MlDsa.Quant.spare", [`Signer.hard, `Signer.Leaky.hard, `Signer.Lazy.red, `Signer.Lazy.hashes]),
  -- The other keys are run as in the game.
  ("uses MlDsa.Signer.step", [`Signer.absorb, `Signer.Leaky.absorb]),
  -- Whole tables: xaLaw and padLaw above, and the streams of SampleInBall.
  ("draws Sb", [`Signer.hard, `Signer.hardQ, `Signer.Leaky.hard, `Signer.Leaky.hardQ, `Signer.Real.hard, `Target.planLaw]),
  -- Steps of the adversary are passed on, and tables are called in superposition (Decided.land_call).
  ("uses meas", [`Skel.QL.toReal, `Skel.Q.QP.bind, `Skel.Q.QP.via, `Signer.land, `Target.compile,
    `Skel.QL.RP.bind, `Skel.QL.RP.via, `Signer.Real.land, `Target.Real.compile]),
  ("uses mk", [`Signer.land, `Skel.QL.toReal, `Signer.Real.land, `Target.Real.wide]),
  ("uses MlDsa.Quant.insOf", [`Signer.land, `Target.compile]),
  ("uses MlDsa.Quant.perm", [`Target.compile]),
  ("decides = on B XQ Y reg", [`Signer.land]),
  ("decides = on Tern", [`Target.compile, `Target.Real.wide]),
  -- A step of the solver on more registers. The test that it is an instrument always passes (Target.Real.wide_eq).
  ("decides ∀ VR Pt Ball reg le Real rsum l Y nrmR appR", [`Target.Real.wide]),
  ("uses Sig.Real.instCommRing", [`Target.Real.wide]),
  ("uses Sig.Real.instLE", [`Target.Real.wide]),
  ("uses Skel.QL.rsum", [`Target.Real.wide]),
  ("uses Skel.QL.nrmR", [`Target.Real.wide]),
  ("uses Skel.QL.appR", [`Target.Real.wide]),
  ("uses uB", [`Signer.reg, `Target.reg]),
  ("lists Tern", [`Target.reg]),
  -- The step to one oracle: spare values, tables of round bits and sizes, and the numbering of keys and challenges.
  ("draws Aux", [`Target.step, `Target.reduceQ, `Target.Real.reduce]),
  ("uses pts", [`Target.reduceQ, `Target.Real.reduce]),
  ("draws Round hMul Nat total", [`Target.drawn]),
  ("draws _", [`Target.drawn]),
  ("lists _", [`FinSum.instFinTProd]),
  ("decides = on _", [`Target.drawn, `Target.step, `Target.compile]),
  ("decides = on X", [`Target.reduceQ, `Target.Real.reduce]),
  ("decides ∀ Nat lt ofNat Int", [`Target.parse]),
  ("uses Classical.ofNonempty", [`Target.compile]),
  ("gives a large number to thresholds", [`Target.table]),
  ("gives a large number to instRankedFinOfNeZeroNat", [`Target.small]),
  -- The simulator of the sponge: states of 200 bytes.
  ("draws St", [`Sponge.Sim.step]),
  ("decides = on St", [`Sponge.follow, `Sponge.Sim.step]),
  -- The game, in the claims themselves.
  ("uses MlDsa.Signer.unfit", [`Claim]),
  ("uses MlDsa.Processor.resultsOn", [`Claim]),
  -- A displacement.
  ("gives a large number to at0", [`Small.Pat.eat])]
/-- A list of a whole type that is handed to one of these is a law to draw from. -/
def draws (e : Expr) : Bool := [`Skel.lazy, `Skel.prodF, `Skel.fill, `Skel.Dist.unif].contains e.getAppFn.constName
/-- The applications of constants in e, each once. -/
partial def apps (e : Expr) : Array Expr := (go e (#[], {})).1 where
  go (e : Expr) (s : Array Expr × Std.HashSet Expr) : Array Expr × Std.HashSet Expr :=
    if s.2.contains e then s else
    let (a, seen) := s
    let s := (if e.getAppFn.isConst then a.push e else a, seen.insert e)
    match e with
    | .app .. => (e.getAppArgs.filter fun x => !(draws e && x.isAppOf `FinSum.univ)).foldl (fun s x => go x s)
        (if e.getAppFn.isConst then s else go e.getAppFn s)
    | .lam _ t b _ | .forallE _ t b _ => go b (go t s)
    | .letE _ t v b _ => go b (go v (go t s))
    | .mdata _ b | .proj _ _ b => go b s
    | _ => s
/-- The value of a closed number. -/
partial def number (env : Environment) (e : Expr) : Option Nat := match e.getAppFnArgs with
  | (``OfNat.ofNat, #[.const ``Nat _, .lit (.natVal n), _]) => some n
  | (``HPow.hPow, #[.const ``Nat _, _, _, _, a, b]) => do pure ((← number env a) ^ min 4096 (← number env b))
  | (``HShiftLeft.hShiftLeft, #[.const ``Nat _, _, _, _, a, b]) => do pure ((← number env a) <<< min 4096 (← number env b))
  | (``HMul.hMul, #[.const ``Nat _, _, _, _, a, b]) => do pure ((← number env a) * (← number env b))
  | (``HAdd.hAdd, #[.const ``Nat _, _, _, _, a, b]) => do pure ((← number env a) + (← number env b))
  | (``HSub.hSub, #[.const ``Nat _, _, _, _, a, b]) => do pure ((← number env a) - (← number env b))
  | (c, #[]) => match e, env.find? c with
    | .lit (.natVal n), _ => some n
    | _, some (.defnInfo v) => if v.type == mkConst ``Nat then number env v.value else none
    | _, _ => none
  | _ => none
def names (e : Expr) : String :=
  let l := e.getUsedConstants.toList.filter (!·.toString.contains "inst") |>.map (·.last)
  if l.isEmpty then "_" else " ".intercalate l
/-- What a definition does that a fast program cannot do as written: it decides a proposition by classical logic, chooses, draws from or
lists a whole type, opens a law, applies a matrix, calls a definition of the library or of the games that does such things, or hands a number of 2^32 or more to a loop of the library or to one of our functions. -/
def costly (env : Environment) (heavy : NameSet) (value : Expr) : List String := (apps value).toList.flatMap fun e =>
  let (f, x) := e.getAppFnArgs
  let (own, s) := (ours (home env f), f.toString)
  if f == ``Classical.propDecidable then (x.toList.take 1).map fun p =>
    "decides " ++ if p.isEq then "= on " ++ names p.getAppArgs[0]! else if p.isForall then "∀ " ++ names p else p.getAppFn.constName.toString
  else if f == `Problems.unifT then (x.toList.take 1).map (s!"draws {names ·}")
  else if draws e then (x.toList.filter (·.isAppOf `FinSum.univ)).map (s!"draws {names ·.getAppArgs[0]!}")
  else if [`FinSum.univ, `FinSum.FinT.elems, `FinSum.card, `Finset.univ, `Fintype.elems].contains f then (x.toList.take 1).map (s!"lists {names ·}")
  else if [`Skel.Dist.mk, `Skel.Dist.atoms, `Skel.Dist.E, `Skel.Dist.Pr, `Skel.Dist.mass, `Skel.Dist.pmf, `Skel.Dist.restrict, `Skel.Dist.casesOn,
      `Skel.Prog.run, `Skel.Prog.out, `Skel.Q.QP.den, `Skel.Q.QP.born, `Skel.Q.QP.meas, `Skel.Q.Ins.mk, `Skel.QL.RP.meas, `Skel.QL.InsR.mk,
      `Skel.Q.Reg.pts, `Skel.Q.Reg.uB].contains f then [s!"uses {f.last}"]
  else if heavy.contains f then [s!"uses {f}"]
  else if !(env.find? f matches some (.defnInfo _)) || s.contains "DecidableEq" || s.contains "instFinT" then []
  else if own || [`List, `Array].contains f.getRoot || s.contains "ecidable" || s.contains "range" || s.contains "Range" ||
      [``Nat.fold, ``Nat.repeat, ``Nat.all, ``Nat.any, ``Nat.forM, ``Nat.foldM, ``Fin.foldl, ``Fin.foldr].contains f then
    ((x.toList.filterMap (number env ·)).filter (2 ^ 32 ≤ ·)).map fun _ => s!"gives a large number to {f.last}"
  else []

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Challenge }, { module := `Signer.Decided }] {} (level := .private)
  let claims := env.constants.fold (init := #[]) fun a c ci => if home env c == `Challenge then a ++ ci.value?.toArray else a
  let named := claims.flatMap fun v => (apps v).filter (statements.contains ·.getAppFn.constName)
  -- Std.Direct names its last step, Target.direct, itself
  let games := [`MlDsa.Signer.Std.Direct, `MlDsa.Target.lossD, `FinSum.card].foldl (·.insert ·)
    (reach env false (game ++ statements.toArray.erase `MlDsa.Signer.Std.Direct))
  let under := reach env false (named.flatMap (·.getUsedConstants) ++ tests.map (·.1))
  let proof (c : Name) := env.find? c matches some (.thmInfo _)
  let heavy := under.filter fun c => (!ours (home env c) || games.contains c) && !c.toString.contains "instFinT" &&
    [``Classical.choice, `FinSum.FinT.elems, `Skel.Dist.E, `Skel.Prog.run].any (calls env c).contains
  let mut met : List (Name × String) := []
  for c in under do
    if !ours (home env c) || proof c || games.contains c then continue
    if let some r := declRangeExt.find? (level := .exported) env c <|> declRangeExt.find? (level := .server) env c then
      IO.println s!"at reductions {home env c} {r.range.pos.line} {r.range.endPos.line}"
    if c.last.startsWith "match_" then continue
    let d := if c.last == "_f" then c.getPrefix else c
    if let some (.defnInfo v) := env.find? c then met := met ++ (costly env heavy v.value).eraseDups.map (d.replacePrefix `MlDsa .anonymous, ·)
  met := met ++ ((named.flatMap (·.getAppArgs)).toList.flatMap (costly env heavy)).eraseDups.map (`Claim, ·)
  let allowed := listed.flatMap fun (s, l) => l.map (·, s)
  let bad := (met.filter (!allowed.contains ·)).map (fun (c, s) => s!"not listed: {c} {s}") ++
    (allowed.filter fun x => (env.contains x.1 || env.contains (`MlDsa ++ x.1)) && !met.contains x).map (fun (c, s) => s!"listed without use: {c} {s}") ++
    (tests.toList.filter fun (t, p) => !(env.find? t).any (·.type.getUsedConstants.contains p)).map (s!"no test {·.1}")
  for s in bad do IO.println s!"FAULT {s}"
  IO.println s!"{named.size} statements, {met.length} listed places, {bad.length} faults"
  pure (if bad.isEmpty && !named.isEmpty then 0 else 1)
