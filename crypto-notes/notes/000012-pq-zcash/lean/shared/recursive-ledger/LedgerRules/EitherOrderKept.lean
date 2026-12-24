import LedgerRules.EitherOrderHash
/-! Profile E, kept form: nothing is proved after the press. Rows ride; a block keeps c_1 .. c_r of each cell and asks for L and the rows themselves; there is no join.
    L is stored under a cell's public words, which its relation does not read, and anyone can store it anew. The device's request also names al and tk of the row it answers. -/
namespace LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (em : Bool) (Hs : Hist) (e : Nat)
inductive FactK (W : Type) | k (f : Fact W) | l (c : W) (x : SPub W U) | row (c d s : W) | free (c d s : W) deriving DecidableEq
def FactK.un : FactK W → FactE W | .k f => .k f | .l c _ => .l c | .row c d s => .row c d s | .free c d s => .free c d s
def FactE.at (m : SPub W U) : FactE W → FactK W | .k f => .k f | .l c => .l c m | .row c d s => .row c d s | .free c d s => .free c d s
def RK (f : FactK W) : WitE W → Option (List (W × W)) := RE o P Hs e f.un
def poolK (z : CwE W) : List (FactK W) := (poolE o z).map (FactE.at z.1)
abbrev OpK (W : Type) := SPub W U ⊕ W × LWit W U Bool     -- store L anew; a lift
def postFK : OpK W → List (FactK W) → Option (FactK W)
  | .inl m, [.l c _] => some (.l c m)
  | .inr y, [.k f] => (postF o P y [f]).map .k
  | _, _ => none
def postK : OpK W → List (FactK W × WitE W) → Option (FactK W × WitE W)
  | .inl m, [(.l c _, w)] => some (.l c m, w)
  | .inr y, [(.k f, .k w)] => (post o P y [(f, w)]).map fun r => (.k r.1, .k r.2)
  | _, _ => none
def liftK : Stp W → Step (FactK W) (WitE W) (OpK W) | .own f w => .own (.k f) (.k w) | .via y l => .via (.inr y) (l.map .k)
def Ce.tabK (y : Ce W) : List (FactK W × WitE W) := (y.tab o).map fun z => (z.1.at y.x, z.2)
def dFK : FactK W → Doc W | .l c x => .tup 1 [.w c, dFact (.s x)] | f => dFE f.un
def Fact.cell : Fact W → Option (SPub W U) | .s x => some x | _ => none
def unS (l : List (Fact W)) : List (FactK W) := (l.filter (·.cell.isNone)).map .k
/-- what a block asks in place of its S facts -/
def keptE (l : List (Fact W)) (ws : List (W × List W)) : Option (List (FactK W)) := let xs := l.filterMap Fact.cell
  if xs.length = ws.length ∧ ∀ y ∈ ws, y.2.length = e then some (unS l ++ (xs.zip ws).flatMap (poolK o)) else none
def coreEK (low : W → U) (ar : List (Blk W) → Arch W (Hs.S W)) (full : Bool) : Core W :=
  let c := coreV o P em Hs low ar; let d := coreE o P em Hs e low ar full true; let f (ch : List (Blk W × List (W × List W))) : List (Blk W) := ch.map (·.1)
  { coreE o P em Hs e low ar full true with
    Fact := FactK W, Op := OpK W, Blk := Blk W × List (W × List W), SReq := SReq W × List W, dF := inferInstance
    bare := fun | .row .. => true | _ => false
    docFact := dFK, docOp := Sum.elim (fun x => .tup 0 [dFact (.s x)]) (.tup 1 [c.docOp ·]), docBlk := fun b => .cons (c.docBlk b.1) (dl (fun y => .ws (y.1 :: y.2)) b.2)
    docSReq := fun q => .cons (dSReq q.1) (.ws q.2), sign := fun sd q => d.sign sd q.1
    sreq := fun p _ => (p.q, [p.au, coE o p.tmp (p.q.hd.spub o P p.q.lo) 1 0])
    txs := fun b => c.txs b.1, tagOf := fun ch b => c.tagOf (f ch) b.1
    apply := fun s b => (c.apply s b.1).bind fun r => (keptE o e r.2.1 b.2).map (r.1, ·, r.2.2)
    R := RK o P Hs e, postF := postFK o P, post := postK o P
    moves := fun b look => d.moves b.1 fun | .k f => look (.k f) | _ => none
    accept := fun k d ch => c.accept k d (f ch), part := fun k d ch => c.part k d (f ch), ask := fun k d ch => c.ask k d (f ch)
    prove := fun ks d ch p ss _ fee dp co => (c.prove ks d (f ch) p ss [] fee dp co).map fun r => let l := Plan.chains o P e p
      ((r.1, l.map (·.cw o)), (r.2.1.filter fun | .own (.s _) _ => false | _ => true).map liftK ++ (l.flatMap (·.tabK o)).map (fun z => .own z.1 z.2), r.2.2)
    job := fun k ch => d.job k (f ch)
    serve := fun _ _ _ => ([], none), store := fun ch => (c.store (f ch)).map liftK, absorb := fun _ _ _ _ => ()
    rowKey := fun | .k f => c.rowKey f | _ => none
    claims := fun k => (unS (c.claims k.1).1 ++ k.2.flatMap (poolK o), [])
    agg := fun ch op ks co => (c.agg (f ch) op (ks.map (·.1)) co).map fun r => ((r.1, (List.map (·.1.m o P) r.1).flatMap fun m =>
      ((ks.flatMap (·.2)).filter (·.1.m == m)).eraseDups), r.2.map liftK)
    mkBlk := fun _ ks => let l := Doc.sortOn o.lt (fun k : Pack W × List (CwE W) => dPackS o P k.1) ks; (l.map (·.1), l.flatMap (·.2.map (·.2))) }
/-- the node under the kept form of profile E -/
def nodeEK (P : Par) (Hs : Hist) (em : Bool) (cap : Option Nat) (e : Nat) (full : Bool) : Design := fun _ _ o => prof o (coreEK o P em Hs e (fun _ => 0) (arch o P Hs) full) cap
end LedgerRules.ChainCircuits
