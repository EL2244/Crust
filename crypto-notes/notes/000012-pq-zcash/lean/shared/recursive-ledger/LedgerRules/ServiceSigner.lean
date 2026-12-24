import LedgerRules.SyncServiceNode
import LedgerRules.EitherOrderHash
import LedgerRules.EffectingWord
/-! The object in the games: recursive view, service, either-order signer with one SIGNED word cc a cell. The words end the memo field,
    so txid reads them. Packs and blocks ask, in place of S(f), for L(g, cc), which reads no txid (it is filed under one, and anyone can file it anew), and the row R(f, cc); nothing joins them.
    Ideal: cc = H(tk, theta, g) is one word for H_cc(H(al, tk), u_2); the row is the box's signature on f under tk (t = 1); the other row comes first and lies below.
    A missing word reads as 0, which no row opens. The device's request also names tk and theta of the row it answers. -/
namespace LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (em : Bool) (Hs : Hist)
def ccw (y : SPub W U × LW W U Bool × W × W) : W := shift o y.2.2.2 y.2.2.1 (noM o y.1)
def Plan.cc (p : Plan W) : List W := (List.range p.q.hd.As.length).map fun j => (((p.links o P).map (ccw o))[j]?).getD (zero o)
/-- the plan as it is signed and proved -/
def Plan.fin (p : Plan W) : Plan W := p.withMemo (p.q.hd.memo ++ p.cc o P)
def RB : FactW W → WitW W → Option (List (W × W))
  | .k f, .k w => R o P Hs box f w
  | .l x v, .l w t => RW o P Hs (.l (noM o x) v) (.l w t)
  | .row x v, .row key th => if v == shift o key th (noM o x) then some [(key, itemS (val o) x)] else none
  | _, _ => none
def expB (b : Body W) : Fact W → List (FactW W)
  | .s x => let v := b.toHd.cc.getD x.k.toNat (zero o); [.l x v, .row x v]
  | f => [.k f]
def Pack.factsB (k : Pack W) : List (FactW W) := k.flatMap fun y => (y.1.facts o P y.2.2).flatMap (expB o y.1)
abbrev OpB (W : Type) := W ⊕ W × LWit W U Bool     -- file L under another txid; a lift
def postFB : OpB W → List (FactW W) → Option (FactW W)
  | .inl m, [.l x v] => some (.l { x with m } v) | .inl _, _ => none | .inr y, l => postFW o P (some y) l
def postB : OpB W → List (FactW W × WitW W) → Option (FactW W × WitW W)
  | .inl m, [(.l x v, w)] => some (.l { x with m } v, w) | .inl _, _ => none | .inr y, l => postW o P (some y) l
def stepB : Stp W → Step (FactW W) (WitW W) (OpB W) | .own f w => .own (.k f) (.k w) | .via y l => .via (.inr y) (l.map .k)
def dFB : FactW W → Doc W | .k f => dFact f | .l x v => .tup 3 [dFact (.s x), .w v] | .row x v => .tup 4 [dFact (.s x), .w v]
def noS : Stp W → Bool | .own (.s _) _ => false | _ => true
def rowsB (y : SPub W U × LW W U Bool × W × W) : List (FactW W × WitW W) :=
  [(.l y.1 (ccw o y), .l y.2.1 y.2.2.1), (.row y.1 (ccw o y), .row y.2.2.2 y.2.2.1)]
variable [SvOrd] (low : W → U) (ar : List (Blk W) → Arch W (Hs.S W)) (full : Bool)
/-- on plans that hold their words. full: the job holds L's witnesses too -/
def coreB0 : Core W := let c := coreL o P em Hs low ar; let d := coreW o P Hs low ar full
  { coreL o P em Hs low ar with
    Fact := FactW W, Wit := WitW W, Op := OpB W, docOp := Sum.elim .w c.docOp, SReq := SReq W × List W, dF := inferInstance, bare := d.bare, docFact := dFB, docWit := d.docWit
    docSReq := fun q => .cons (dSReq q.1) (.ws q.2), sign := fun sd q => d.sign sd q.1
    sreq := fun p _ => (p.q, p.au :: (p.q.cells.take 1).map fun c => o.H DomainTagNumber.co [p.tmp, c.z])
    apply := fun s b => (c.apply s b).map fun r => (r.1, List.flatMap (Pack.factsB o P) b, r.2.2)
    R := RB o P Hs, postF := postFB o P, post := postB o P, moves := d.moves, job := d.job, rowKey := d.rowKey
    prove := fun ks dk ch p ss _ fee dp co => (c.prove ks dk ch p ss [] fee dp co).map fun r =>
      (r.1, (r.2.1.filter noS).map stepB ++ ((Plan.links o P p).flatMap (rowsB o)).map (fun z => .own z.1 z.2), r.2.2)
    serve := fun ch q co => ((c.serve ch q co).1.map stepB, none), store := fun ch => (c.store ch).map stepB, absorb := fun _ _ _ _ => ()
    claims := fun k => (if Pack.door o P em k then Pack.factsB o P k else [.k (noFact o P)], [])
    agg := fun ch op ks co => (c.agg ch op ks co).map fun r => (r.1, r.2.map stepB) }
/-- host and prover append the words; heads and screens show the memo without them -/
def coreB : Core W := let c := coreB0 o P em Hs low ar full
  { coreB0 o P em Hs low ar full with
    head := fun b => { c.head b with memo := (Body.toHd b).rest.memo }
    sign := fun sd q => (c.sign sd q).map fun r => ({ r.1 with memo := q.1.hd.rest.memo }, r.2)
    sreq := fun p => c.sreq (Plan.fin o P p), prove := fun ks dk ch p => c.prove ks dk ch (Plan.fin o P p), job := fun ks ch p => c.job ks ch (Plan.fin o P p) }
def nodeHE (P : Par) (Hs : Hist) (em full : Bool) : Design := fun _ _ o => coreB o P em Hs (fun _ => 0) (arch o P Hs) full
end LedgerRules.ChainCircuits
