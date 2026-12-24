import LedgerRules.KeyLeaf
import LedgerRules.NodeCore
import LedgerRules.EitherOrderShift
/-! Profile E (either order on hashes) in the games, over the node's core. S(f) = L(c_r) and r = e + 1 rows along the chain c_0 .. c_r, all on s = H(c_0, txid).
    L shows c_r only and reads no txid. Ideal: the first row is the box's signature under tk (the games' accounts have one key, t = 1); the later rows run the true relation;
    BLAKE3's chaining is nested hashing under one tag; nu, rw, bd and the round's blob lie below the row. No extra field: coins come from Plan.tmp. -/
namespace LedgerRules.ChainCircuits
abbrev DomainTagNumber.bl := 202
abbrev DomainTagNumber.es := 204
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (em : Bool) (Hs : Hist) (e : Nat)
inductive FactE (W : Type) | k (f : Fact W) | l (c : W) | row (c d s : W) | free (c d s : W) deriving DecidableEq
/-- l: the cell (m is free), the opening, (al, tk) of each row; row: al, and tk (first row) or ask (later rows) -/
inductive WitE (W : Type) | k (w : Wit W) | l (x : SPub W U) (w : LW W U Bool) (y : W × W) (ks : List (W × W)) | row (al a : W)
def cv0 (x : SPub W U) : W := o.H DomainTagNumber.bl [x.A, x.m, (val o).n x.k, x.Ap]
def noM (x : SPub W U) : SPub W U := { x with m := zero o }
def stpE (c : W) (y : W × W) : W := o.H DomainTagNumber.bl [c, y.1, y.2]
def sOf (x : SPub W U) : W := o.H DomainTagNumber.es [cv0 o (noM o x), x.m]
def RE : FactE W → WitE W → Option (List (W × W))
  | .k (.s x), .l _ w _ _ => if okL o P x w then some (if w.hd && !P.off .sSig then [(w.au, sOf o x)] else []) else none
  | .k (.s _), _ => none
  | .k f, .k w => R o P Hs box f w
  | .l c, .l x w y ks => if okL o P x w ∧ ks.length = e ∧ c = ks.foldl (stpE o) (stpE o (cv0 o x) y) ∧ (w.hd → y.2 = w.au) then some [] else none
  | .row c d s, .row al tk => if d = stpE o c (al, tk) then some [(tk, s)] else none
  | .free c d _, .row al a => if d = stpE o c (al, o.H DomainTagNumber.tk [a]) then some [] else none
  | _, _ => none
/-- a cell in the pool: its public part, c_1 and the chain c_2 .. c_r -/
abbrev CwE (W : Type) := SPub W U × W × List W
def frees (s : W) : W → List W → List (FactE W) | _, [] => [] | c, d :: l => .free c d s :: frees s d l
/-- a cell's facts in the pool: L on c_r, the first row from c_0 to c_1, then the free rows along c_1 .. c_r, the rows all on s -/
def poolE (z : CwE W) : List (FactE W) := .l (z.2.2.getLastD z.2.1) :: .row (cv0 o (noM o z.1)) z.2.1 (sOf o z.1) :: frees (sOf o z.1) z.2.1 z.2.2
abbrev OpE (W : Type) := CwE W ⊕ W × LWit W U Bool     -- the batch's slot; a lift
def postFE : OpE W → List (FactE W) → Option (FactE W)
  | .inl z, l => if z.2.2.length = e ∧ l = poolE o z then some (.k (.s z.1)) else none
  | .inr y, [.k f] => (postF o P y [f]).map .k
  | _, _ => none
def postE : OpE W → List (FactE W × WitE W) → Option (FactE W × WitE W)
  | .inl z, a :: l => (postFE o P e (.inl z) (a.1 :: l.map (·.1))).map (·, a.2)
  | .inr y, [(.k f, .k w)] => (post o P y [(f, w)]).map fun r => (.k r.1, .k r.2)
  | _, _ => none
def liftE : Stp W → Step (FactE W) (WitE W) (OpE W) | .own f w => .own (.k f) (.k w) | .via y l => .via (.inr y) (l.map .k)
/-- a = 1: al of row n; a = 2: the secret of an extra row -/
def coE (tmp : W) (x : SPub W U) (a n : Nat) : W := o.H DomainTagNumber.co [tmp, o.H DomainTagNumber.dig [o.num a, cv0 o (noM o x), o.num n]]
/-- cell, opening, (al, tk) of the first row, (al, ask) of the others -/
structure Ce (W : Type) where
  x : SPub W U
  w : LW W U Bool
  y : W × W
  as : List (W × W)
def Plan.chains (p : Plan W) : List (Ce W) := (p.links o P).map fun y => let c := coE o p.tmp y.1
  ⟨y.1, y.2.1, (c 1 0, if y.2.1.hd then p.au else box.au o (c 2 0)), (List.range e).map fun n => (c 1 (n + 1), c 2 (n + 1))⟩
def keyE (y : W × W) : W × W := (y.1, o.H DomainTagNumber.tk [y.2])
def cws : W → List (W × W) → List W | _, [] => [] | c, y :: l => stpE o c (keyE o y) :: cws (stpE o c (keyE o y)) l
def Ce.cw (y : Ce W) : CwE W := let c := stpE o (cv0 o (noM o y.x)) y.y; (y.x, c, cws o c y.as)
def Ce.wit (y : Ce W) : WitE W := .l (noM o y.x) y.w y.y (y.as.map (keyE o))
def Ce.tab (y : Ce W) : List (FactE W × WitE W) := (poolE o (y.cw o)).zip (y.wit o :: (y.y :: y.as).map fun a => .row a.1 a.2)
def Ce.steps (y : Ce W) : List (Step (FactE W) (WitE W) (OpE W)) := (y.tab o).map (fun z => .own z.1 z.2) ++ [.via (.inl (y.cw o)) (poolE o (y.cw o))]
def dPr (l : List (W × W)) : Doc W := dl (fun y => .ws [y.1, y.2]) l
def dCw (z : CwE W) : Doc W := .cons (dFact (.s z.1)) (.ws (z.2.1 :: z.2.2))
def dFE : FactE W → Doc W
  | .k f => .tup 0 [dFact f] | .l c => .tup 1 [.w c] | .row c d s => .tup 2 [.ws [c, d, s]] | .free c d s => .tup 3 [.ws [c, d, s]]
def dWE : WitE W → Doc W
  | .k w => .tup 0 [dWit w] | .l x w y ks => .tup 1 [dFact (.s x), dL w, dPr (y :: ks)] | .row a b => .tup 2 [.ws [a, b]]
/-- A pack of the pool shows its chains; any stranger's step strips them, or (ride) only the close does.
    full: the job also holds L's witnesses, the extra rows' secrets and txid. -/
def coreE (low : W → U) (ar : List (Blk W) → Arch W (Hs.S W)) (full ride : Bool) : Core W := let c := coreV o P em Hs low ar
  { coreV o P em Hs low ar with
    Fact := FactE W, Wit := WitE W, Op := OpE W, Pack := Pack W × List (CwE W), dF := inferInstance
    bare := fun | .row .. => true | _ => false
    docFact := dFE, docWit := dWE, docOp := Sum.elim (.tup 0 [dCw ·]) (.tup 1 [c.docOp ·]), docPack := fun k => .cons (c.docPack k.1) (dl dCw k.2)
    apply := fun s b => (c.apply s b).map fun r => (r.1, r.2.1.map .k, r.2.2)
    R := RE o P Hs e, postF := postFE o P e, post := postE o P e
    moves := fun b look => moves o P b fun f => (look (.k f)).bind fun | .k w => some w | _ => none
    sign := fun sd q => (c.sign sd q).map fun r => (r.1, r.2.map fun s => (s.1, sOf o (q.hd.spub o P q.lo)))
    prove := fun ks d ch p ss _ fee dp co => (c.prove ks d ch p ss [] fee dp co).map fun r => let l := Plan.chains o P e p
      ((r.1, l.map (·.cw o)), (r.2.1.filter fun | .own (.s _) _ => false | _ => true).map liftE ++ l.flatMap (·.steps o), r.2.2)
    job := fun ks ch p ss fee dp => (.cons (c.job ks ch p ss fee dp).1
      (if full then dl (fun y => .list [dWE (y.wit o), dPr y.as, .ws [coE o p.tmp y.x 2 0, y.x.m]]) (Plan.chains o P e p) else .nil), [])
    serve := fun _ _ _ => ([], none), store := fun ch => (c.store ch).map liftE, absorb := fun _ _ _ _ => ()
    rowKey := fun | .k f => c.rowKey f | _ => none
    packTxs := fun k => c.packTxs k.1
    claims := fun k => ((c.claims k.1).1.map .k ++ k.2.flatMap (poolE o), [])
    agg := fun ch op ks co => (c.agg ch op (ks.map (·.1)) co).map fun r => ((r.1, if ride then (List.map (·.1.m o P) r.1).flatMap fun m =>
      ((ks.flatMap (·.2)).filter (·.1.m == m)).eraseDups else []), r.2.map liftE)
    mkBlk := fun ch ks => c.mkBlk ch (ks.map (·.1)) }
/-- the node under profile E -/
def nodeE (P : Par) (Hs : Hist) (em : Bool) (cap : Option Nat) (e : Nat) (full ride : Bool) : Design := fun _ _ o => prof o (coreE o P em Hs e (fun _ => 0) (arch o P Hs) full ride) cap
end LedgerRules.ChainCircuits
