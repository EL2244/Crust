import Proof.Top.Command
import Proof.Port.Wrap
import Proof.Port.Parts
/-!
# The command `c_function`

`c_function N P "f" sig` defines `N.fs`, `N.body` and `N.fn`, and proves `N.found`, `N.own` and `N.flat`: run in `wrapped P`, the function is `N.fn`.
The kernel checks the run in parts: `N.first` starts at `N.at0`, `N.part1` leads from there to `N.at1`, and so on up to `N.last`.
-/
namespace PQ.Port
open NistP.Edge PQ.Top Lean Elab Command Meta Parts
open Isa (Fn Stmt Atom)
open Isa.Sym (Trie)

set_option maxRecDepth 100000
/-! The forms that the kernel evaluates. -/
def partIn (c : Option String) (globs : Trie Obj) (g : Sig) (n : Nat) (a : At) (stop : Tree → St → Against (List Atom)) (halt : Point → Tree) :=
  part stop halt (plainEnv globs g.tight c) n a
def pausedAt (a : At) (stop : Tree → St → Against (List Atom)) (halt : Point → Tree) := paused stop halt a
def lastIn (g : Sig) (a : At) := last g.tight g.outSizes a
kernelize partIn
kernelize pausedAt
kernelize lastIn

def LeadsIn (c : Option String) (globs : Trie Obj) (g : Sig) (outs : List Atom) := Leads (plainEnv globs g.tight c) g.tight g.outSizes outs
theorem LeadsIn.part (c globs g outs n a b) (e : ∀ stop halt, partIn.k c globs g n a stop halt = pausedAt.k b stop halt)
    (l : LeadsIn c globs g outs b) : LeadsIn c globs g outs a := Leads.part (n := n) rfl (by rwa [partIn.k_eq, pausedAt.k_eq] at e) l
theorem LeadsIn.last (c globs g outs a) (e : lastIn.k g a = some outs) : LeadsIn c globs g outs a := Leads.last (by rwa [lastIn.k_eq] at e)
theorem LeadsIn.run (c globs g fs F body outs a) (e : first g fs F body = some a) (l : LeadsIn c globs g outs a) :
    runTight c globs g fs F = some (body, outs) := Leads.run e l

/-- The number of steps in a part. -/
def steps : Nat := 1000

/-- The point after one more part, found by compiled code. -/
unsafe def onward (E : Top.Env) (a : At) : BaseIO (Option At) := do
  let point ← IO.mkRef a.point
  let r := part (fun _ S l => some (S, l)) (fun p => unsafeBaseIO do point.set p; pure (.stuck 0)) E steps a
  let some (S, l) := r | return none
  return some ⟨← point.get, S, l⟩

/-- The proof that the run yields `fn`, from a theorem for each part. -/
unsafe def proveRun (N : Name) (E : Top.Env) (a : At) (args : Array Expr) (fsE bodyE fn : Expr) : MetaM Expr := do
  let (body, outs) := (mkApp (mkConst ``Fn.body) fn, mkApp (mkConst ``Fn.outs) fn)
  let total := a.todo.length
  let starts := (Isa.Word.pieces a.todo).foldl (fun s c => s.push (s.back! + c.length)) #[0]
  let write (i : Nat) (a : At) : MetaM Expr := Isa.Kernel.M.run do
    -- the statements to come, from the piece of `fn` in which they begin
    let done := total - a.todo.length
    let j := (starts.findIdx (done < ·)) - 1
    let piece := fn.constName! ++ .mkSimple s!"part{j}"
    let (l, n) := if (← getEnv).contains piece then (mkConst piece, done - starts[j]!) else (body, done)
    let l := if a.todo.isEmpty then mkApp (mkConst ``List.nil [0]) (mkConst ``Stmt) else
      if n == 0 then l else mkApp3 (mkConst ``List.drop [0]) (mkConst ``Stmt) (mkRawNatLit n) l
    Isa.Kernel.addPlain (N ++ .mkSimple s!"at{i}") (mkConst ``At) <| mkApp3 (mkConst ``At.mk)
      (← define (N ++ .mkSimple s!"point{i}") (mkConst ``Point) (unsafeCast a.point)) (← define (N ++ .mkSimple s!"st{i}") (mkConst ``St) (unsafeCast a.st)) l
  let mut ats := #[← write 0 a]
  byKernel (N ++ `first) (mkApp4 (mkConst ``first) args[2]! fsE bodyE body) (← mkAppM ``Option.some #[ats[0]!])
  let mut a := a
  repeat
    if a.point matches .back _ _ [] then break
    let some b ← onward E a | throwError "the run stops"
    let e ← write ats.size b
    let (l, r) := (mkAppN (mkConst ``partIn.k) (args ++ #[mkRawNatLit steps, ats.back!]), mkApp (mkConst ``pausedAt.k) e)
    let (type, value) ← forallBoundedTelescope (← inferType r) (some 2) fun xs _ => do
      pure (← mkForallFVars xs (← mkEq (mkAppN l xs) (mkAppN r xs)), ← mkLambdaFVars xs (← mkEqRefl (mkAppN r xs)))
    Isa.Sym.addDeep <| .thmDecl { name := N ++ .mkSimple s!"part{ats.size}", levelParams := [], type, value }
    (a, ats) := (b, ats.push e)
  byKernel (N ++ `last) (mkApp2 (mkConst ``lastIn.k) args[2]! ats.back!) (← mkAppM ``Option.some #[outs])
  let mut p := mkAppN (mkConst ``LeadsIn.last) (args ++ #[outs, ats.back!, mkConst (N ++ `last)])
  for i in (List.range (ats.size - 1)).reverse do
    p := mkAppN (mkConst ``LeadsIn.part) (args ++ #[outs, mkRawNatLit steps, ats[i]!, ats[i + 1]!, mkConst (N ++ .mkSimple s!"part{i + 1}"), p])
  return mkAppN (mkConst ``LeadsIn.run) (args ++ #[fsE, bodyE, body, outs, ats[0]!, mkConst (N ++ `first), p])

def addFunction (N p : Name) (f : String) (ge : Expr) (callee : Option String) : TermElabM Unit := deep do
  let gv ← unsafe evalExpr Sig (mkConst ``Sig) ge
  let raw ← unsafe evalExpr Program (mkConst ``Program) (mkConst p)
  let pv := wrapped raw
  let globs := globsOf raw.data 0
  let fs := reached { pv with funcs := pv.funcs.filter (some ·.1 != callee) } (plainEnv globs gv) f
  let some F := pv.funcs.lookup f | throwError "no function"
  let some (body, outs) := runTight callee globs gv fs F | throwError "refused: {((whole (plainEnv globs gv.tight callee) fs gv.tight F).text.splitOn "\n").reverse.take 6}"
  let pair ← mkAppM ``Prod #[mkConst ``String, mkConst ``Func]
  let (fsE, bodyE) ← Isa.Kernel.M.run do
    pure (← unsafe define (N ++ `fs) (mkApp (mkConst ``List [0]) pair) (unsafeCast fs), ← unsafe define (N ++ `body) (mkConst ``Func) (unsafeCast F))
  Isa.Sym.addFnAuto (N ++ `fn) ⟨gv.size, body, outs⟩
  let args := #[toExpr callee, mkConst (p ++ `globs), ge]
  let fn := mkConst (N ++ `fn)
  let v ← mkAppM ``Option.some #[← mkAppM ``Prod.mk #[mkApp (mkConst ``Fn.body) fn, mkApp (mkConst ``Fn.outs) fn]]
  let some a := first gv fs F body | throwError "no start"
  let value ← unsafe proveRun N (plainEnv globs gv.tight callee) a args fsE bodyE fn
  Isa.Sym.addDeep <| .thmDecl
    { name := N ++ `flat, levelParams := [], type := ← mkEq (mkAppN (mkConst ``runTight) (args ++ #[fsE, bodyE])) v, value }
  let funcs := mkApp (mkConst ``Program.funcs) (mkApp (mkConst ``wrapped) (mkConst p))
  byKernel (N ++ `own) (← mkAppM ``List.lookup #[toExpr f, funcs]) (← mkAppM ``Option.some #[bodyE])
  let look ← withLocalDeclD `e pair fun e => do
    pure (← mkLambdaFVars #[e] (← mkAppM ``List.lookup #[← mkAppM ``Prod.fst #[e], funcs]),
      ← mkLambdaFVars #[e] (← mkAppM ``Option.some #[← mkAppM ``Prod.snd #[e]]))
  byKernel (N ++ `found) (← mkAppM ``List.map #[look.1, fsE]) (← mkAppM ``List.map #[look.2, fsE])
  Isa.Sym.addDeep <| .thmDecl
    { name := N ++ `wf, levelParams := [], value := ← Isa.Sym.proveWf fn
      type := ← mkEq (mkApp2 (mkConst ``Isa.wfBody) (mkApp (mkConst ``Fn.nIn) fn) (mkApp (mkConst ``Fn.body) fn)) (mkConst ``true) }

elab "c_function " N:ident P:ident f:str g:term:max c:(str)? : command => liftTermElabM do
  let ge ← instantiateMVars (← Term.elabTermEnsuringType g (mkConst ``Sig) <* Term.synthesizeSyntheticMVarsNoPostponing)
  addFunction ((← getCurrNamespace) ++ N.getId) (← realizeGlobalConstNoOverload P) f.getString ge (c.map (·.getString))

end PQ.Port
