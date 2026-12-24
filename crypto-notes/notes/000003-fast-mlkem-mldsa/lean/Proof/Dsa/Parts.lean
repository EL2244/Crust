import Proof.Top.Command
import Proof.Routine.Later
/-! # A long symbolic execution of C in the kernel, in pieces -/
namespace PQ.Top
open NistP.Edge Lean Elab Command Meta
open Isa.Sym (Trie)
variable [π : Perm]

/-- The tree without the subtrees of `most` whose number, counted from k, is not i modulo m. A long execution is checked in m such pieces. -/
def Tree.piece (m i : Nat) : Tree → Nat → Tree
  | .call a b r, k => .call a b (r.piece m i k)
  | .bin a b c d r, k => .bin a b c d (r.piece m i k)
  | .cast a b c r, k => .cast a b c (r.piece m i k)
  | .test c y n, k => .test c (y.piece m i k) (n.piece m i k)
  | .upTo a b r, k => .upTo a b (r.piece m i k)
  | .sub t r, k => .sub (bif Nat.beq i 0 then t else .stuck 0) (r.piece m i k)
  | .most c t r, k => .most c (bif Nat.beq (k % m) i then t else .stuck 0) (r.piece m i (k + 1))
  | .loop c v b, k => .loop c v (b.piece m i k)
  | t, _ => t

kernelize Tree.piece

def Pieces (m : Nat) (a b : Tree) : Nat → Prop
  | 0 => True
  | i + 1 => Tree.piece.k m i a 1 = Tree.piece.k m i b 1 ∧ Pieces m a b i

variable {π}

theorem Pieces.all {m a b} : ∀ {n}, Pieces m a b n → ∀ i < n, a.piece m i 1 = b.piece m i 1
  | n + 1, h, i, lt => (Nat.lt_succ_iff_lt_or_eq.1 lt).elim (h.2.all i) fun e => e ▸ Tree.piece.k_eq ▸ h.1

theorem piece_inj {m} (pos : 0 < m) (a : Tree) : ∀ b k, (∀ i < m, a.piece m i k = b.piece m i k) → a = b := by
  induction a <;> intro b k h <;> have z := h 0 pos <;> cases b <;> simp only [Tree.piece, reduceCtorEq] at z h <;> try exact z
  case call.call ih _ _ _ | upTo.upTo ih _ _ _ | loop.loop ih _ _ _ =>
    injection z with e1 e2; subst e1 e2; congr 1; exact ih _ _ fun i l => by injection h i l
  case bin.bin ih _ _ _ _ _ => injection z with e1 e2 e3 e4; subst e1 e2 e3 e4; congr 1; exact ih _ _ fun i l => by injection h i l
  case cast.cast ih _ _ _ _ => injection z with e1 e2 e3; subst e1 e2 e3; congr 1; exact ih _ _ fun i l => by injection h i l
  case test.test i1 i2 _ _ _ =>
    injection z with e1; subst e1; congr 1
    · exact i1 _ _ fun i l => by injection h i l
    · exact i2 _ _ fun i l => by injection h i l
  case sub.sub _ i2 _ _ => injection z with e1; congr 1; exact i2 _ _ fun i l => by injection h i l
  case most.most _ _ _ _ i2 _ _ _ =>
    injection z with e1; subst e1; congr 1
    · have := h _ (Nat.mod_lt k pos); rw [Nat.beq_refl] at this; injection this
    · exact i2 _ _ fun i l => by injection h i l

theorem Pieces.eq {m a b} (h : Pieces (m + 1) a b (m + 1)) : a = b := piece_inj (Nat.succ_pos m) a b 1 h.all

/-- The trees of this file, for later commands. -/
initialize trees : IO.Ref (Std.HashMap Name Tree) ← IO.mkRef {}

/-- Like `c_tree`, in pieces; `N.tree_eq` is left to `kernel_join`. -/
elab "c_long " N:ident P:ident f:str g:term:max pick:term:max sig:term:max strict:term:max y:term:max : command => liftTermElabM <| deep do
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
  trees.modify (·.insert N tree)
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
  let run := mkAppN (mkConst ``runIn.k) (args ++ #[fsE, body])
  let m := (tree.text.splitOn "most").length / 3
  let ran ← if m = 0 then later (N ++ `run) run treeE else do
    let mut all := mkConst ``True.intro
    for i in [0:m + 1] do
      let lit ← Isa.Kernel.M.run (unsafe define (N ++ .mkSimple s!"piece{i}") (mkConst ``Tree) (unsafeCast (tree.piece (m + 1) i 1)))
      let cut (t : Expr) := mkApp4 (mkConst ``Tree.piece.k) (mkRawNatLit (m + 1)) (mkRawNatLit i) t (mkRawNatLit 1)
      let b := N ++ .mkSimple s!"cut{i}"
      let a ← later (N ++ .mkSimple s!"ran{i}") (cut run) lit
      byKernel b (cut treeE) lit
      all := mkApp4 (mkConst ``And.intro) (← mkEq (cut run) (cut treeE))
        (mkApp4 (mkConst ``Pieces) (mkRawNatLit (m + 1)) run treeE (mkRawNatLit i)) (← mkEqTrans a (← mkEqSymm (mkConst b))) all
    pure (mkApp4 (mkConst ``Pieces.eq) (mkRawNatLit m) run treeE all)
  assuming (N ++ `tree_eq) (← mkEq (mkAppN (mkConst ``whole) #[mkConst (N ++ `env), fsE, ge, body]) treeE)
    (← mkEqTrans (← (args ++ #[fsE, body]).foldlM (fun a b => mkCongrFun a b) (← mkEqSymm (mkConst ``runIn.k_eq))) ran)
  let funcs := mkApp (mkConst ``Program.funcs) (mkApp (mkConst ``linked) (mkConst p))
  byKernel (N ++ `own) (← mkAppM ``List.lookup #[toExpr f.getString, funcs]) (← mkAppM ``Option.some #[body])
  let look ← withLocalDeclD `e (← mkAppM ``Prod #[mkConst ``String, fty]) fun e => do
    pure (← mkLambdaFVars #[e] (← mkAppM ``List.lookup #[← mkAppM ``Prod.fst #[e], funcs]),
      ← mkLambdaFVars #[e] (← mkAppM ``Option.some #[← mkAppM ``Prod.snd #[e]]))
  byKernel (N ++ `found) (← mkAppM ``List.map #[look.1, fsE]) (← mkAppM ``List.map #[look.2, fsE])

end PQ.Top
