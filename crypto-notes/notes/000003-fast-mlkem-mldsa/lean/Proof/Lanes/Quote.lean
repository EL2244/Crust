import Proof.Lanes.Find
import Proof.Lanes.Kernel
import Isa.Sym.Extract
/-! # Terms for the kernel -/
namespace PQ.Lanes
open Isa Isa.Sym Lean Meta Elab

/-- Numbers as raw literals, which the kernel handles without unfolding. -/
class Quote (α : Type) where
  ty : Expr
  q : α → Expr
export Quote (q)

instance : Quote Nat := ⟨mkConst ``Nat, mkRawNatLit⟩
instance : Quote Bool := ⟨mkConst ``Bool, toExpr⟩
instance : Quote Int := ⟨mkConst ``Int, fun
  | .ofNat n => mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)
  | .negSucc n => mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)⟩
instance {α} [Quote α] : Quote (List α) := ⟨mkApp (mkConst ``List [0]) (Quote.ty α), fun l =>
  l.foldr (fun x r => mkApp3 (mkConst ``List.cons [0]) (Quote.ty α) (q x) r) (mkApp (mkConst ``List.nil [0]) (Quote.ty α))⟩
instance {α β} [Quote α] [Quote β] : Quote (α × β) :=
  ⟨prodT (Quote.ty α) (Quote.ty β), fun x => pairE (Quote.ty α) (Quote.ty β) (q x.1) (q x.2)⟩

def con (c : Name) (args : List Expr) : Expr := mkAppN (mkConst c) args.toArray

open Command in
/-- `quoting T`: the instance for an inductive type without parameters. -/
elab "quoting " t:ident : command => do
  let n ← liftTermElabM (realizeGlobalConstNoOverload t)
  let info ← getConstInfoInduct n
  let f := mkIdent (n ++ `quote)
  let alts ← info.ctors.toArray.mapM fun c => do
    let k ← getConstInfoCtor c
    let xs := (List.range k.numFields).toArray.map fun i => mkIdent (Name.mkSimple s!"x{i}")
    let qs ← xs.mapM fun x => `(q $x)
    `(Parser.Term.matchAltExpr| | @$(mkIdent c) $xs* => con $(quote c) [$qs,*])
  elabCommand (← `(partial def $(mkIdent (`_root_ ++ f.getId)) (x : $t) : Expr :=
    letI : Quote $t := ⟨mkConst $(quote n), $f⟩
    match x with $alts:matchAlt*))
  elabCommand (← `(instance : Quote $t := ⟨mkConst $(quote n), $f⟩))

quoting Ts
quoting Val
quoting Sl
quoting How
quoting Cond
quoting Zero
quoting Ent
quoting Found
quoting Path
quoting Slots
quoting Keep
quoting Mode
quoting Subst
quoting Ref
quoting Leaf
quoting Ext
quoting Cmd
quoting Lin
quoting Opd
quoting ROp
quoting RStep
quoting Step
quoting Target
quoting Lemma

def share (e : Expr) : Expr := ShareCommon.shareCommon' e

/-- Runs the commands of each piece, and gives for each the theorem `runCmds.k G cmds S = some S'`.
Returns the names of states, lists and theorems. -/
def addChunks (N fnName : Name) (G : Expr) (Gv : Given) (f : Fn) (per : Nat) (cmds : Array Cmd) :
    MetaM (Array (Expr × Expr × Expr × Expr × Name) × Array (List Found)) := do
  let ps := Isa.Word.pieces f.body
  let starts := (ps.foldl (fun (a : Array Nat × Nat) p => (a.1.push a.2, a.2 + (p.filter (·.width > 0)).length)) (#[], 0)).1
  -- cuts lie before statements that define a node
  let cutParts := (List.range ps.size).filter fun k => k > 0 && k % per == 0 && ps[k]!.head!.width > 0 && ps[k-1]!.getLast!.width > 0
  let asserts (k : Nat) := ((ps.extract 0 k).toList.map fun p => (p.filter (·.width == 0)).length).sum
  let chunks := allocate cmds (cutParts.map fun k => starts[k]! + asserts k)
  let restE (i : Nat) : Expr := if i == 0 then mkApp (mkConst ``Fn.body) (mkConst fnName)
    else if i > cutParts.length then mkApp (mkConst ``List.nil [0]) (mkConst ``Stmt)
    else mkConst (fnName ++ Name.mkSimple s!"part{cutParts[i-1]!}")
  let mut S : State := ⟨f.nIn, f.body, .nil, []⟩
  let mut slots := mkConst ``Slots.nil
  let mut next := mkApp (mkConst ``Fn.nIn) (mkConst fnName)
  let mut res := #[]
  let mut outs := #[]
  for h : i in [0:chunks.size] do
    let some S' := runCmds Gv chunks[i] S | throwError "the commands of piece {i} fail"
    let nm (s : String) := N ++ Name.mkSimple s!"{s}{i}"
    let cs ← addPlain (nm "cmds") (Quote.ty (List Cmd)) (share (q chunks[i]))
    let out ← addPlain (nm "found") (Quote.ty (List Found)) (share (q S'.out))
    let slots' ← addPlain (nm "slots") (mkConst ``Slots) (share (q S'.slots))
    let a := con ``State.mk [next, restE i, slots, q ([] : List Found)]
    let b := con ``State.mk [q S'.next, restE (i + 1), slots', out]
    let ty := mkApp (mkConst ``Option [0]) (mkConst ``State)
    addRefl (nm "run") ty (con `PQ.Lanes.runCmds.k [G, cs, a]) (optE (mkConst ``State) b)
    res := res.push (cs, a, b, out, nm "run")
    outs := outs.push S'.out
    S := { S' with out := [] }; slots := slots'; next := q S'.next
  return (res, outs)

end PQ.Lanes
