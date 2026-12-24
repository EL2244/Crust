import LedgerRules.NodeCore
/-! Profile W (either order) in the games, on the node. S(f) = L(f; vk) and a clear row under vk; the shift is ideal:
    vk = H(key, theta, f). One press signs the item f of cell lo; later cells inherit along the chain. -/
namespace LedgerRules.ChainCircuits
abbrev DomainTagNumber.sh := 250
structure LW (W N B : Type) where
  (au z rest zP restP : W)
  (blinds blindsP : List W)  -- blinding words bl of this cell and of the cell before (P)
  (lo hi : N)
  hd : B                  -- this cell is signed
def openA (A : Alg W N B) (P : Par) (au z rest : W) (blinds : List W) (lo hi : N) : W :=
  cellOf A (rkOf A P (A.H DomainTagNumber.al [z, u A P .i_al_rng (A.n2 lo hi)]) (blinds.map (owOf A au))) rest
def Lcore (A : Alg W N B) (P : Par) (x : SPub W N) (w : LW W N B) : Cks W N B :=
  [(.sOpen, .eqW A.tt x.A (openA A P w.au w.z w.rest w.blinds w.lo w.hi)), (.sHi, .isT A.tt (A.lt x.k w.hi)),
   (.sLo, .isT (A.not w.hd) (A.lt w.lo x.k)), (.slot 40, .eqW (A.not w.hd) x.Ap (openA A P w.au w.zP w.restP w.blindsP w.lo w.hi))]

variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist)
inductive FactW (W : Type) | k (f : Fact W) | l (x : SPub W U) (vk : W) | row (x : SPub W U) (vk : W) deriving DecidableEq
inductive WitW (W : Type) | k (w : Wit W) | l (w : LW W U Bool) (th : W) | row (key th : W)
def shift (key th : W) (x : SPub W U) : W := o.H DomainTagNumber.sh [key, th, itemS (val o) x]
def okL (x : SPub W U) (w : LW W U Bool) : Bool := w.blinds.length == P.C && w.blindsP.length == P.C && P.ok (Lcore (val o) P x w)
def RW : FactW W → WitW W → Option (List (W × W))
  | .k (.s x), .l w _ => if okL o P x w then some (if w.hd && !P.off .sSig then [(w.au, itemS (val o) x)] else []) else none
  | .k (.s _), _ => none
  | .k f, .k w => R o P Hs box f w
  | .l x vk, .l w th => if okL o P x w && (!w.hd || vk == shift o w.au th x) then some [] else none
  | .row x vk, .row key th => if vk == shift o key th x then some [(key, itemS (val o) x)] else none
  | _, _ => none
abbrev OpW (W : Type) := Option (W × LWit W U Bool)     -- none: strip
def postFW : OpW W → List (FactW W) → Option (FactW W)
  | none, [.l x v, .row y t] => if x = y ∧ v = t then some (.k (.s x)) else none
  | some y, [.k f] => (postF o P y [f]).map .k
  | _, _ => none
def postW : OpW W → List (FactW W × WitW W) → Option (FactW W × WitW W)
  | none, [a, b] => (postFW o P none [a.1, b.1]).map (·, a.2)
  | some y, [(.k f, .k w)] => (post o P y [(f, w)]).map fun r => (.k r.1, .k r.2)
  | _, _ => none
def stepW : Stp W → Step (FactW W) (WitW W) (OpW W) | .own f w => .own (.k f) (.k w) | .via y l => .via (some y) (l.map .k)
/-- L's witness, theta and the row's key (a fresh one off the head), cell by cell -/
def Plan.links (p : Plan W) : List (SPub W U × LW W U Bool × W × W) :=
  let lo : U := .ofNat p.q.lo; let hi : U := .ofNat p.q.hi; let rest (c : Cell W) := (c.link o P p.au lo hi).rest (val o) P
  (p.q.cells.zip (p.q.cells.take 1 ++ p.q.cells)).zipIdx.map fun ((c, b), i) => let th := o.H DomainTagNumber.co [p.tmp, c.z]
    (p.q.hd.spub o P (p.q.lo + i), ⟨p.au, c.z, rest c, b.z, rest b, c.blinds, b.blinds, lo, hi, i == 0⟩, th, if i = 0 then p.au else box.au o th)
def dL (w : LW W U Bool) : Doc W := .list [.ws [w.au, w.z, w.rest, w.zP, w.restP], .ws w.blinds, .ws w.blindsP, dn w.lo, dn w.hi, db w.hd]
def dFW : FactW W → Doc W
  | .k f => .tup 0 [dFact f] | .l x v => .tup 1 [dFact (.s x), .w v] | .row x v => .tup 2 [dFact (.s x), .w v]
/-- A pack of the pool shows its keys; any stranger's step strips them, or (ride) only the close does.
    full: the job holds L's witnesses too. -/
def coreW (low : W → U) (ar : List (Blk W) → Arch W (Hs.S W)) (full : Bool) (ride := false) : Core W := let c := coreV o P true Hs low ar
  { coreV o P true Hs low ar with
    Fact := FactW W, Wit := WitW W, Op := OpW W, Pack := Pack W × List (SPub W U × W), dF := inferInstance
    bare := fun | .row .. => true | _ => false
    docFact := dFW, docOp := fun y => dl c.docOp y.toList, docPack := fun k => .cons (c.docPack k.1) (dl (fun y => dFW (.l y.1 y.2)) k.2)
    docWit := fun | .k w => .tup 0 [dWit w] | .l w t => .tup 1 [dL w, .w t] | .row a t => .tup 2 [.w a, .w t]
    apply := fun s b => (c.apply s b).map fun r => (r.1, r.2.1.map .k, r.2.2)
    R := RW o P Hs, postF := postFW o P, post := postW o P
    moves := fun b look => moves o P b fun f => (look (.k f)).bind fun | .k w => some w | _ => none
    sign := fun sd q => (c.sign sd q).map fun r => (r.1, r.2.map fun s => (s.1, itemS (val o) (q.hd.spub o P q.lo)))
    prove := fun ks d ch p ss _ fee dp co => (c.prove ks d ch p ss [] fee dp co).map fun r =>
      let l := (Plan.links o P p).map fun y => (y, shift o y.2.2.2 y.2.2.1 y.1)
      ((r.1, l.map fun y => (y.1.1, y.2)), (r.2.1.filter fun | .own (.s _) _ => false | _ => true).map stepW ++ l.flatMap (fun ((x, w, t, k), v) =>
        [.own (.l x v) (.l w t), .own (.row x v) (.row k t), .via none [.l x v, .row x v]]), r.2.2)
    job := fun ks ch p ss fee dp => (.cons (c.job ks ch p ss fee dp).1
      (if full then dl (fun y => .cons (dL y.2.1) (.ws [y.2.2.1, y.1.m])) (Plan.links o P p) else .nil), [])
    serve := fun _ _ _ => ([], none), store := fun ch => (c.store ch).map stepW, absorb := fun _ _ _ _ => ()
    rowKey := fun | .k f => c.rowKey f | _ => none
    packTxs := fun k => c.packTxs k.1
    claims := fun k => ((c.claims k.1).1.map .k ++ k.2.flatMap fun y => [.l y.1 y.2, .row y.1 y.2], [])
    agg := fun ch op ks co => (c.agg ch op (ks.map (·.1)) co).map fun r => ((r.1, if ride then (List.map (·.1.m o P) r.1).flatMap fun m =>
      ((ks.flatMap (·.2)).filter (·.1.m == m)).eraseDups else []), r.2.map stepW)
    mkBlk := fun ch ks => c.mkBlk ch (ks.map (·.1)) }
def keyed : List (FactW W) → List W → Option (List (FactW W))
  | .k (.s x) :: l, v :: r => (keyed l r).map ([.l x v, .row x v] ++ ·)
  | .k (.s _) :: _, [] => none
  | f :: l, r => (keyed l r).map (f :: ·)
  | [], r => if r.isEmpty then some [] else none
/-- Rows ride, and a block keeps one word a cell: it asks for L and the row under that word. -/
def coreKw (low : W → U) (ar : List (Blk W) → Arch W (Hs.S W)) (full : Bool) : Core W :=
  let c := coreW o P Hs low ar full true; let f (ch : List (Blk W × List W)) : List (Blk W) := ch.map (·.1)
  { coreW o P Hs low ar full true with
    Blk := Blk W × List W, docBlk := fun b => .cons (c.docBlk b.1) (.ws b.2), txs := fun b => c.txs b.1
    apply := fun s b => (c.apply s b.1).bind fun r => (keyed r.2.1 b.2).map (r.1, ·, r.2.2)
    tagOf := fun ch b => c.tagOf (f ch) b.1, moves := fun b => c.moves b.1, mkBlk := fun _ ks =>
      let l := Doc.sortOn o.lt (fun k : Pack W × List (SPub W U × W) => dPackS o P k.1) ks; (l.map (·.1), l.flatMap (·.2.map (·.2)))
    accept := fun k d ch => c.accept k d (f ch), part := fun k d ch => c.part k d (f ch), prove := fun k d ch => c.prove k d (f ch)
    job := fun k ch => c.job k (f ch), ask := fun k d ch => c.ask k d (f ch), serve := fun ch => c.serve (f ch)
    store := fun ch => c.store (f ch), absorb := fun k d ch => c.absorb k d (f ch), agg := fun ch => c.agg (f ch) }
/-- form 0: strangers strip; 1: rows ride, joined at the close (0 B); 2: rows ride, 32 B a cell kept -/
def designWf (P : Par) (two : Bool) (K : Nat) (full : Bool) (form : Nat) : Design := fun _ _ o =>
  if form = 2 then coreKw o P (hGap P two K) (fun _ => 0) (arch o P _) full else coreW o P (hGap P two K) (fun _ => 0) (arch o P _) full (form == 1)
def designW (P : Par) (two : Bool) (K : Nat) (full : Bool) : Design := fun _ _ o => coreW o P (hGap P two K) (fun _ => 0) (arch o P _) full
end LedgerRules.ChainCircuits
