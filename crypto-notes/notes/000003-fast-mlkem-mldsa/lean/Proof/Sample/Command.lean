import Proof.Sample.Find
import Proof.Sample.Pieces
import Proof.Routine.Extract
import Proof.Routine.Later
/-!
# The command for samplers

`sampler N p "symbol" shape [("label", m), ..]` cuts the code at the labels (where the bytes that are left are counted in steps
of `m`), finds the certificate and lets the kernel check each head. `sampler_find` and `sampler_end` leave the long checks to `kernel_part`.
-/
namespace PQ.Sample
open Isa Isa.Core X86 Sym Lean Elab Command Meta

local instance (priority := high) : ToExpr Nat := ⟨mkRawNatLit, mkConst ``Nat⟩
local instance (priority := high) : ToExpr Int :=
  ⟨fun | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n) | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n), mkConst ``Int⟩
local instance (priority := high) : ToExpr W := ⟨Isa.Word.wordExpr, mkApp (mkConst ``BitVec) (mkRawNatLit 64)⟩
local instance {α : Type} [ToExpr α] : ToExpr (Trie α) := ⟨trieE (toTypeExpr α) fun _ => toExpr, mkApp (mkConst ``Trie) (toTypeExpr α)⟩
local instance (priority := high) : ToExpr SV := ⟨svE, mkConst ``SV⟩

deriving instance ToExpr for Atom
deriving instance ToExpr for Slice
deriving instance ToExpr for Val
deriving instance ToExpr for Head
deriving instance ToExpr for Def
deriving instance ToExpr for Flag
deriving instance ToExpr for Why
deriving instance ToExpr for Item
deriving instance ToExpr for Method
deriving instance ToExpr for Act
deriving instance ToExpr for Acts
deriving instance ToExpr for Leaf
deriving instance ToExpr for Plan

deriving instance ToExpr for Stmt
deriving instance ToExpr for Store
deriving instance ToExpr for Load
deriving instance ToExpr for Run
deriving instance ToExpr for Know

def setting (p : Name) (sym : String) (g cuts : Term) : TermElabM (Find.Setting × Nat × Expr) := do
  let pv ← unsafe evalExpr Program (mkConst ``Program) (mkConst p)
  let ge ← instantiateMVars (← Term.elabTermEnsuringType g (mkConst ``Shape))
  let gv ← unsafe evalExpr Shape (mkConst ``Shape) ge
  let ty ← Term.elabType (← `(List (String × Nat)))
  let cv ← unsafe Term.evalTerm (List (String × Nat)) ty cuts
  let e ← entryOf p sym
  let cuts ← cv.mapM fun (l, m) => do pure (← entryOf p s!"L{sym}_{l}", m)
  pure (⟨gv, pv, cfgOf pv (Trie.ofList pv.code), SMem.init pv.data, cuts, Find.live gv pv e, {}⟩, e, ge)

def define {α : Type} [ToExpr α] (n : Name) (a : α) : CoreM Expr := addPlain n (toTypeExpr α) (toExpr a)

def heavy : Act → Bool
  | .group (_ :: _ :: _) how .. => how.counted
  | _ => false

/-- Proves that the steps of a way pass.  Each costly part is a separate theorem, kept in `memo` for other ways. -/
def proveWay (nm : Name) (w : Way) (we ge xe hs K0 : Expr) (memo : IO.Ref (Std.HashMap Expr Expr)) : TermElabM Expr := do
  let sym (n : Name) : MetaM Expr := mkEqSymm (mkConst n)
  let mut wrap : Array (Expr → Expr → Expr × Expr) := #[]
  let mut cur := #[]
  let mut a := w.leaf.acts
  let mut K := w.h.know w.R
  let mut Ke := K0
  let mut j := 0
  repeat
    let .act x r := a | break
    a := r
    let .group items how v i := x | cur := cur.push x; continue
    if !heavy x then cur := cur.push x; continue
    let id (s : String) := nm ++ Name.mkSimple s!"{s}{j}"
    let some K1 := several w cur.toList K | throwError "refused"
    let some K2 := easy w K1 items how v i | throwError "refused"
    let (pe, K1e, K2e) := (← define (id "acts") cur.toList, ← define (id "before") K1, ← define (id "after") K2)
    let opt := toTypeExpr (Option Know)
    addRefl (id "ok") opt (optE (mkConst ``Know) K1e) (mkApp3 (mkConst ``several.k) we pe Ke)
    let (ie, he) := (toExpr items, toExpr how)
    addRefl (id "easy") opt (optE (mkConst ``Know) K2e) (mkAppN (mkConst ``easy.k) #[we, K1e, ie, he, natE v, natE i])
    let (se, te) := (toExpr w.R.stores[i]!, toExpr ((tablesOf how).map (w.R.loads[·]!)))
    let claim := mkAppN (mkConst ``hard.k) #[ge, xe, toExpr K1.src, natE K1.ahead, se, ie, natE v, toExpr (renumber how), te]
    let hn ← match (← memo.get)[claim]? with
      | some n => pure n
      | none => do
        let h ← later (id "hard") claim (mkConst ``Bool.true)
        memo.modify (·.insert claim h)
        pure h
    let pair ← mkAppM ``Prod.mk #[optE (mkConst ``Store) se, ← mkAppM ``Prod.mk #[← mkAppM ``List.map #[mkApp (mkConst ``Option.some [0]) (mkConst ``Load), te],
      ← mkAppM ``Prod.mk #[toExpr K1.src, natE K1.ahead]]]
    let (p1, p2, p3, p4, Kb, ah, src) := (← sym (id "ok"), ← sym (id "easy"), ← mkEqRefl pair, hn, Ke, K1.ahead, toExpr K1.src)
    wrap := wrap.push fun rest prf =>
      let g := mkAppN (mkConst ``Act.group) #[ie, he, natE v, natE i]
      let rest1 := mkApp2 (mkConst ``Acts.act) g rest
      let prf1 := mkAppN (mkConst ``acts_group) #[we, hs, rest, K1e, K2e, ie, he, natE v, natE i, se, te, src, natE ah, p2, p3, p4, prf]
      (mkAppN (mkConst ``List.foldr [0, 0]) #[mkConst ``Act, mkConst ``Acts, mkConst ``Acts.act, rest1, pe],
       mkAppN (mkConst ``acts_more) #[we, hs, pe, rest1, Kb, K1e, p1, prf1])
    (K, Ke, cur, j) := (K2, K2e, #[], j + 1)
  let last ← define (nm ++ `last) (cur.toList.foldr Acts.act a)
  addRefl (nm ++ `ok) (mkConst ``Bool) (mkConst ``Bool.true) (mkApp4 (mkConst ``acts.k) we hs last Ke)
  let first := (last, mkAppN (mkConst ``acts_last) #[we, hs, last, Ke, ← sym (nm ++ `ok)])
  pure (wrap.foldr (fun f x => f x.1 x.2) first).2

elab "sampler_find " N:ident p:ident s:str g:term:max cuts:term:max : command => do
  let N := (← getCurrNamespace) ++ N.getId
  liftTermElabM <| withTheReader Core.Context ({ · with maxRecDepth := 1000000, maxHeartbeats := 0 }) do
    let p ← realizeGlobalConstNoOverload p
    let (X, e, ge) ← setting p s.getString g cuts
    let (heads, res) ← ofExcept (Find.search X e)
    let hs ← define (N ++ `heads) heads.toList
    let c := mkApp2 (mkConst ``cfgOf) (mkConst p) (mkConst (p ++ `trie))
    let m := mkConst (p ++ `mem)
    let mut prf := mkApp4 (mkConst ``Each.nil) ge c m hs
    let memo ← IO.mkRef {}
    let mut rest := listE (mkConst ``Head) []
    for ((h, r), j) in (heads.zip res).zipIdx.reverse do
      if let some why := Find.blameHead X heads.toList h r then throwError "head {j}: {why}"
      let nm := N ++ Name.mkSimple s!"head{j}"
      let some (Rs, rev) := view X.c X.m h r.plan | throwError "head {j}"
      let he ← define nm h
      let revE ← addChained (nm ++ `rev) entryT (rev.map toExpr)
      let defs ← define (nm ++ `defs) (defsOf rev)
      let idv := rev.reverse.map (·.1)
      let ids ← addChained (nm ++ `ids) natT (idv.map natE)
      let x := mkApp3 (mkConst ``Text.mk) c m defs
      let mut ways := mkApp5 (mkConst ``Ways.nil) ge x hs he ids
      let mut RsE := listE (mkConst ``Run) []
      let mut lsE := listE (mkConst ``Leaf) []
      for ((R, l), k) in (Rs.zip r.leaves).zipIdx.reverse do
        let wn := nm ++ Name.mkSimple s!"way{k}"
        let Re ← define (wn ++ `run) R
        let le ← define (wn ++ `leaf) l
        let we := mkAppN (mkConst ``Way.mk) #[ge, x, he, Re, le, ids]
        let q ← proveWay wn ⟨X.g, ⟨X.c, X.m, defsOf rev⟩, h, R, l, idv⟩ we ge x hs (mkApp2 (mkConst ``Head.know) he Re) memo
        ways := mkAppN (mkConst ``Ways.cons) #[ge, x, hs, he, ids, Re, le, RsE, lsE, q, ways]
        RsE := mkApp3 (mkConst ``List.cons [0]) (mkConst ``Run) Re RsE
        lsE := mkApp3 (mkConst ``List.cons [0]) (mkConst ``Leaf) le lsE
      let vt := prodT (listT (mkConst ``Run)) (listT entryT)
      addRefl (nm ++ `view) (mkApp (mkConst ``Option [0]) vt) (optE vt (pairE (listT (mkConst ``Run)) (listT entryT) RsE revE))
        (mkApp4 (mkConst ``view.k) c m he (toExpr r.plan))
      addRefl (nm ++ `defs_eq) (toTypeExpr (Trie Stmt)) defs (mkApp (mkConst ``defsOf) revE)
      addRefl (nm ++ `ids_eq) (listT natT) ids (← mkAppM ``List.map #[← Term.elabTerm (← `(fun (e : Nat × Stmt) => e.1)) none, ← mkAppM ``List.reverse #[revE]])
      prf := mkAppN (mkConst ``Each.piece) #[ge, c, m, hs, he, toExpr r.plan, lsE, rest, RsE, revE, defs, ids,
        ← mkEqSymm (mkConst (nm ++ `view)), mkConst (nm ++ `defs_eq), mkConst (nm ++ `ids_eq), ways, prf]
      rest := mkApp3 (mkConst ``List.cons [0]) (mkConst ``Head) he rest
    assuming (N ++ `each) (mkApp5 (mkConst ``Each) ge c m hs hs) prf
    discard <| addPlain (N ++ `entry) (mkConst ``Nat) (natE e)

macro "sampler_end " N:ident p:ident s:str g:term:max : command => do
  let id (x : Name) := mkIdent (N.getId ++ x)
  `(kernel_join $(id `each)
    theorem $(id `samples) : Samples $p $s $g :=
      Samples.ofEach (entry := $(id `entry)) (by decide +kernel) $(mkIdent (p.getId ++ `trie_eq)) $(mkIdent (p.getId ++ `mem_eq))
        (by decide +kernel) $(id `each))

macro "sampler " N:ident p:ident s:str g:term:max cuts:term:max : command =>
  `(sampler_find $N $p $s $g $cuts
    kernel_part 0 1 $(mkIdent (N.getId ++ `each))
    sampler_end $N $p $s $g)

end PQ.Sample
