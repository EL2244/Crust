import Proof.Ours
import Proof.Top.Kernels
import Proof.Top.Find
import TCB.Standins
import Proof.Routine.Extract
import NistP.Edge.Include
import Isa.Kernel.Close
/-!
# Commands that run C in the kernel

* `c_text P "file.c"` defines `P`, the reading of the file, and then, as `c_ready P` does, `P.globs` with `P.globs_eq`;
* `c_tree N P "f" sig pick sigOf strict policy` defines `N.fs`, `N.used` (the calls by signature: name, constants, tag), `N.env`, `N.tree`, and proves
  `N.found`, `N.own` (the functions are those of `linked P`) and `N.tree_eq : whole N.env N.fs sig N.body = N.tree`.
-/
namespace PQ.Top
open NistP.Edge Lean Elab Command Meta
open Isa.Sym (Trie)

abbrev Used := List (String × List Nat × List Nat)

def pickIn : Used → String → List Nat → Option (List Nat)
  | [], _, _ => none
  | e :: r, f, c => bif decide (e.2.1 = c) then (bif decide (e.1 = f) then some e.2.2 else pickIn r f c) else pickIn r f c

theorem pickIn_mem : ∀ {u f c t}, pickIn u f c = some t → (f, c, t) ∈ u
  | e :: r, f, c, t, h => by
    rw [pickIn] at h
    by_cases a : e.2.1 = c <;> by_cases b : e.1 = f <;> simp only [a, b, decide_true, decide_false, Bool.cond_true, Bool.cond_false] at h
    · cases h; subst a b; exact List.mem_cons_self ..
    all_goals exact List.mem_cons_of_mem _ (pickIn_mem h)

def envOf (globs : Trie Obj) (g : Sig) (used : Used) (sig : List Nat → Sig) (strict : List Nat → Bool) (hints : Trie Hint) : Env :=
  { globs, nArg := g.params.length, pick := pickIn used, sig, strict, most := 512, trips := 700, hint := given hints }

def runIn (globs : Trie Obj) (g : Sig) (used : Used) (sig : List Nat → Sig) (strict : List Nat → Bool) (hints : Trie Hint)
    (fs : List (String × Func)) (F : Func) : Tree := whole (envOf globs g used sig strict hints) fs g F

set_option maxRecDepth 100000
kernelize runIn

def deep {α} (x : TermElabM α) : TermElabM α :=
  withTheReader Core.Context ({ · with maxHeartbeats := 0, maxRecDepth := 10000000 }) <| withOptions (Elab.async.set · false) x

unsafe def define (n : Name) (ty : Expr) (o : NonScalar) : Isa.Kernel.M Expr := do
  Isa.Kernel.addValue n ty (← Isa.Kernel.quoteValue ty o).1 o

def byKernel (name : Name) (a b : Expr) : MetaM Unit := do
  Isa.Sym.addDeep <| .thmDecl { name, levelParams := [], type := ← mkEq a b, value := ← mkEqRefl b }

elab "c_ready " P:ident : command => do
  liftTermElabM <| deep do
    let p ← realizeGlobalConstNoOverload P
    let v ← unsafe evalExpr Program (mkConst ``Program) (mkConst p)
    let g ← Isa.Kernel.M.run (unsafe define (p ++ `globs) (mkApp (mkConst ``Trie) (mkConst ``Obj)) (unsafeCast (globsOf v.data 0)))
    byKernel (p ++ `globs_eq) (← mkAppM ``globsOf #[mkApp (mkConst ``Program.data) (mkConst p), mkRawNatLit 0]) g

elab "c_text " P:ident file:str : command => do
  elabCommand (← `(c_program $P "narrow:domain" $file))
  elabCommand (← `(c_ready $P))

elab "c_tree " N:ident P:ident f:str g:term:max pick:term:max sig:term:max strict:term:max y:term:max : command => liftTermElabM <| deep do
  let N := (← getCurrNamespace) ++ N.getId
  let p ← realizeGlobalConstNoOverload P
  let term (t : Term) (ty : Expr) := do instantiateMVars (← Term.elabTermEnsuringType t ty <* Term.synthesizeSyntheticMVarsNoPostponing)
  let nats := toTypeExpr (List Nat)
  let tys := #[mkConst ``Sig, ← mkArrow (mkConst ``String) (← mkArrow nats (mkApp (mkConst ``Option [0]) nats)),
    ← mkArrow nats (mkConst ``Sig), ← mkArrow nats (mkConst ``Bool), mkConst ``Policy]
  let (ge, pe, se, te, ye) := (← term g tys[0]!, ← term pick tys[1]!, ← term sig tys[2]!, ← term strict tys[3]!, ← term y tys[4]!)
  let gv ← unsafe evalExpr Sig tys[0]! ge
  let pickV ← unsafe evalExpr (String → List Nat → Option (List Nat)) tys[1]! pe
  let raw ← unsafe evalExpr Program (mkConst ``Program) (mkConst p)
  let pv := linked raw
  let used ← IO.mkRef (#[] : Array (String × List Nat × List Nat))
  let sigV ← unsafe evalExpr (List Nat → Sig) tys[2]! se
  let picked ← IO.mkRef ({} : Std.HashMap (String × List Nat) (Option (List Nat)))
  let sigs ← IO.mkRef ({} : Std.HashMap (List Nat) Sig)
  let E := { envOf (globsOf raw.data 0) gv [] sigV (← unsafe evalExpr (List Nat → Bool) tys[3]! te) .nil with
    sig := fun t => unsafe unsafeBaseIO do
      if let some g := (← sigs.get)[t]? then return g
      sigs.modify (·.insert t (sigV t))
      pure (sigV t)
    pick := fun f c => unsafe unsafeBaseIO do
      if let some r := (← picked.get)[(f, c)]? then return r
      let r := pickV f c
      picked.modify (·.insert (f, c) r)
      if let some t := r then used.modify (·.push (f, c, t))
      pure r }
  let fs := (reached pv E f.getString).filter fun e => (pickV e.1 []).isNone
  let some F := pv.funcs.lookup f.getString | throwError "no function"
  let yv ← unsafe evalExpr Policy tys[4]! ye
  let (hints, tree) ← unsafe findHints yv E fs gv F
  if (tree.text.splitOn "STUCK").length > 1 then throwError "the run is refused:\n{tree.text}"
  let fty := mkConst ``Func
  let body := mkConst (p ++ Name.mkSimple f.getString)
  let (fsE, usedE, hintsE, treeE) ← Isa.Kernel.M.run do
    let es ← fs.mapM fun (e : String × Func) => do
      let c ← if (standins.lookup e.1).isSome then unsafe define (N ++ Name.mkSimple e.1) fty (unsafeCast e.2) else pure (mkConst (p ++ Name.mkSimple e.1))
      mkAppM ``Prod.mk #[toExpr e.1, c]
    let pair ← mkAppM ``Prod #[mkConst ``String, fty]
    pure (← Isa.Kernel.addPlain (N ++ `fs) (mkApp (mkConst ``List [0]) pair) (← mkListLit pair es),
      ← Isa.Kernel.addPlain (N ++ `used) (mkConst ``Used) (toExpr (← used.get).toList),
      ← unsafe define (N ++ `hints) (mkApp (mkConst ``Trie) (mkConst ``Hint)) (unsafeCast (hints.foldl (fun t x => t.set x.1 x.2) Trie.nil)),
      ← unsafe define (N ++ `tree) (mkConst ``Tree) (unsafeCast tree))
  let args := #[mkConst (p ++ `globs), ge, usedE, se, te, hintsE]
  discard <| Isa.Kernel.addPlain (N ++ `env) (mkConst ``Env) (mkAppN (mkConst ``envOf) args)
  byKernel (N ++ `run) (mkAppN (mkConst ``runIn.k) (args ++ #[fsE, body])) treeE
  Isa.Sym.addDeep <| .thmDecl
    { name := N ++ `tree_eq, levelParams := [], type := ← mkEq (mkAppN (mkConst ``whole) #[mkConst (N ++ `env), fsE, ge, body]) treeE
      value := ← mkEqTrans (← (args ++ #[fsE, body]).foldlM (fun a b => mkCongrFun a b) (← mkEqSymm (mkConst ``runIn.k_eq))) (mkConst (N ++ `run)) }
  let funcs := mkApp (mkConst ``Program.funcs) (mkApp (mkConst ``linked) (mkConst p))
  byKernel (N ++ `own) (← mkAppM ``List.lookup #[toExpr f.getString, funcs]) (← mkAppM ``Option.some #[body])
  let look ← withLocalDeclD `e (← mkAppM ``Prod #[mkConst ``String, fty]) fun e => do
    pure (← mkLambdaFVars #[e] (← mkAppM ``List.lookup #[← mkAppM ``Prod.fst #[e], funcs]),
      ← mkLambdaFVars #[e] (← mkAppM ``Option.some #[← mkAppM ``Prod.snd #[e]]))
  byKernel (N ++ `found) (← mkAppM ``List.map #[look.1, fsE]) (← mkAppM ``List.map #[look.2, fsE])

end PQ.Top
