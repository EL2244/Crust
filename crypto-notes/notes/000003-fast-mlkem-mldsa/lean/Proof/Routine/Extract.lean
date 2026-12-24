import Proof.Ours
import Proof.Routine.Sound
import Isa.Sym.Infer
import Mathlib.Data.Nat.ModEq
import Isa.Kernel.Executor
/-!
# Commands that run the executor in the kernel

After `x86_program p ..` (or `a64_program`) and `ready p`:

* `segment N p job until "label" (times)?` or `.. until ret`, with `using [A, B]` for contracts to apply, counts the steps of
  `job : Job` and defines `N.c`, `N.job`, `N.fn` and `N.ok : check p N.job = some (N.c, N.fn)`;
* `routine N p "symbol" sig` does so for the contract of `sig` and adds `N.routine`: from
  `∀ x, P (sig.words x) → N.fn.Pre F x ∧ R (sig.words x) (N.fn.eval F x)` to `Routine p "symbol" sig P R`
  (with `using`, a hypothesis on the contracts comes first).

Compiled code finds the terms; the kernel checks them.
-/
namespace PQ
open Isa Isa.Core Isa.X86 Isa.Sym Lean Elab Command Meta

def Sig.job (g : Sig) (nD entry : Nat) : Job :=
  let c := g.contract nD entry
  { entry, regions := c.regions, aligns := c.aligns, pre := c.pre, pub := c.pub, outs := g.outs nD,
    nArg := g.size + g.saved.length, steps := 0, uses := [] }

partial def countSteps (p : Program) (j : Job) (stop : Stop) : Except String Nat := do
  let some S := j.init p | throw "the precondition is refused"
  let g := j.cfg p
  let rec go (S : St) (G : Guard) (n seen : Nat) : Except String Nat := do
    let .code i := S.rip | throw s!"jump to {repr S.rip}"
    if n > 3000000 then throw "too many steps"
    match stepG g S G with
    | some (S, G) => let (b, seen) := stopped stop S.rip seen; if b then pure (n + 1) else go S G (n + 1) seen
    | none =>
      let why := match (g.code.get i).bind sem with
        | none => "no meaning"
        | some μ => match μ.acc.map fun (a : Access) => (a, (evalE g i S.regs [] a.addr S.B).1) with
          | some (a, v) => s!"access of {a.size} bytes at {repr v}, alignment {a.align} (outside, misaligned, not an input, or a leak)"
          | none => "branch on data, leak or stack discipline"
      throw s!"step {n}, {where_ p i}: {why}"
  go S (.init j S) 0 0

def explain (p : Program) (j : Job) : String :=
  match (j.init p).bind fun S => runG (j.cfg p) j.steps S (.init j S) with
  | none => "the run fails"
  | some (S, _) =>
    let bad := j.outs.filter fun pl => ((valueAt S pl).bind (toAtom · S.B)).isNone
    let pubs := pubNodes j.nArg j.pub S.B.body
    s!"results without a value: {repr (bad.take 8)}; secret leaks: {(S.leaks.filter (!Atom.isPub pubs ·)).length}"

/-- Leaves an equation to the kernel, which checks it by evaluation. -/
elab "kernel_rfl" : tactic => do
  let g ← Tactic.getMainGoal
  let t ← instantiateMVars (← g.getType)
  let some (_, a, _) := t.eq? | throwError "not an equation"
  g.assign (← mkExpectedTypeHint (← mkEqRefl a) t)

def addSegment (N p : Name) (j : Job) (stop : Stop) (uses : List Name) : TermElabM Contract := do
  let pv ← unsafe evalExpr Program (mkConst ``Program) (mkConst p)
  let us ← uses.mapM fun u => unsafe evalExpr Use (mkConst ``Use) (mkConst u)
  let j := { j with uses := us }
  let j := { j with steps := ← ofExcept (countSteps pv j stop) }
  let j := neutralHints pv j
  let some (c, fn) := check pv j | throwError "refused at the end: {explain pv j}"
  addContract (N ++ `c) c
  addJob (N ++ `job) (N ++ `c) j uses
  Isa.Word.addFn (N ++ `fn) fn
  withTheReader Core.Context ({ · with maxHeartbeats := 0 }) <| withOptions (Elab.async.set · false) do
    let (job, c, fn) := (mkConst (N ++ `job), mkConst (N ++ `c), mkConst (N ++ `fn))
    let value ← Isa.Kernel.M.run (unsafe Isa.Kernel.proveCheck (mkConst p) job c fn)
    addDeep <| .thmDecl { name := N ++ `ok, levelParams := [], type := ← Isa.Kernel.checkIs (mkConst p) job c fn, value }
  pure c

elab "ready " p:ident : command => do
  let n ← liftTermElabM (realizeGlobalConstNoOverload p)
  liftTermElabM <| withTheReader Core.Context ({ · with maxHeartbeats := 0 }) <| withOptions (Elab.async.set · false) <|
    Isa.Kernel.M.run (unsafe Isa.Kernel.programTables n)

syntax usesList := " using " "[" ident,* "]"

def usesOf (u : Option (TSyntax ``usesList)) : TermElabM (List Name) :=
  match u with
  | none => pure []
  | some u => u.raw[2].getSepArgs.toList.mapM fun x => realizeGlobalConstNoOverload x

def entryOf (p : Name) (s : String) : TermElabM Nat := do
  let pv ← unsafe evalExpr Program (mkConst ``Program) (mkConst p)
  let some e := pv.labels.lookup s | throwError "no label {s}"
  pure e

elab "segment " N:ident p:ident j:term:max " until " l:(str <|> &"ret") t:(num)? u:(usesList)? : command => liftTermElabM do
  let p ← realizeGlobalConstNoOverload p
  let jv ← unsafe Term.evalTerm Job (mkConst ``Job) j
  let stop ← match l.raw.isStrLit? with
    | some s => do pure (Stop.at (← entryOf p s) ((t.map (·.getNat)).getD 1))
    | none => pure Stop.ret
  discard <| addSegment ((← getCurrNamespace) ++ N.getId) p jv stop (← usesOf u)

elab "routine " N:ident p:ident s:str g:term:max u:(usesList)? : command => do
  let N := (← getCurrNamespace) ++ N.getId
  liftTermElabM do
    let p ← realizeGlobalConstNoOverload p
    let pv ← unsafe evalExpr Program (mkConst ``Program) (mkConst p)
    let ge ← instantiateMVars (← Term.elabTermEnsuringType g (mkConst ``Sig))
    let gv ← unsafe evalExpr Sig (mkConst ``Sig) ge
    let nD := pv.data.length
    let c ← addSegment N p (gv.job nD (← entryOf p s.getString)) .ret (← usesOf u)
    let found := c.post.drop (gv.outs nD).length
    unless looser found (gv.rest nD) do
      throwError "changed: {repr (found.filter fun e => !(gv.rest nD).any (·.1 == e.1))}; not as promised: {repr
        ((gv.rest nD).filter fun e => e.2 != .any && !found.contains e)}"
    unless c.exit == (gv.contract nD 0).exit do throwError "returns to {repr c.exit}"
    discard <| addChained (N ++ `found) (prodT (mkConst ``Place) (mkConst ``Val))
      (found.map fun e => pairE (mkConst ``Place) (mkConst ``Val) (placeE e.1) (valE e.2))
  let id (x : Name) := mkIdent (`_root_ ++ N ++ x)
  let head ← `(Routine.intro (found := $(id `found)) (by decide +kernel) $(id `ok)
    (by kernel_rfl) (by decide +kernel))
  let (F, P, R) := (mkIdent `F, mkIdent `P, mkIdent `R)
  let claim ← `(∀ x, $P (Sig.words $g x) → Fn.Pre $F $(id `fn) x ∧ $R (Sig.words $g x) (Fn.eval $F $(id `fn) x))
  if u.isNone then
    elabCommand (← `(theorem $(id `routine) {$F $P $R} (h : $claim) : Routine $p $s $g $P $R := $head (fun _ _ => uses_nil) h))
  else
    elabCommand (← `(theorem $(id `routine) {$F $P $R} (hu : ∀ env, Loaded env $p → ∀ u ∈ Job.uses $(id `job), Use.Valid env $p $F u)
      (h : $claim) : Routine $p $s $g $P $R := $head hu h))

end PQ
