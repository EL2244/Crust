import LedgerRules.GiftMemo
import LedgerRules.DefaultMemo
/-! The joint Plan under the default memo: every coin of a part (r, indices, voids, fillers) comes from its ck, which binds ask, seat, offer and lists. -/
namespace LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (Au : Auth) (V : Vs W)
/-- r.pub: own net; tb: a list for each payee; inn, A: the offer (none, 0: the last seat); tf: shares of vbal; ws: a shared account's gifts -/
structure JAsk (W : Type) where
  r : PS.Ask W
  tb : List Sh := []
  tf : Sh := []
  seat : Seat
  inn : Option (W × U)
  ws : Option (List W) := none
  A : W
structure JPart (W : Type) where
  p : Plan W × U
  op : List (W × Sh)
  ys : List (Payee W)
  ck : W
  j : Nat
  A : W      -- the last cell word
namespace Vs
open PS
/-- the change rides on the record only at the last seat; else it is an own payee, also at value 0 (hosts retest on it) -/
def rec1 (a : JAsk W) : Bool := a.inn.isNone
def cellsJ (a : JAsk W) : Nat := max (a.r.to.length + (!rec1 a).toNat) (P.cells (a.r.ins.length + a.r.to.length + 1))
def ckJ (au vr : W) (a : JAsk W) : Option W := let z := zero o; let r := a.r; let s := a.seat
  (draft o P (fun _ => true) (fun y => pakV o au vr y.2) ((s.tip - 1) / P.E) ⟨r.ins, (z, r.chg.toNat, z) :: r.to.map fun y => (V.s.fp o y.1, y.2.1.toNat, o.H DomainTagNumber.stx y.2.2),
    r.pub, r.cap.toNat, z, [V.s.par o, o.num 2, a.A, (val o).pk (.ofNat s.lo) (.ofNat s.n) (.ofNat s.tip) s.vbal, o.H DomainTagNumber.dig (a.inn.toList.map fun i => (stub o i.1 i.2).cell (val o) P),
      o.H DomainTagNumber.dig (a.ws.toList.map (o.H DomainTagNumber.dig)), o.H DomainTagNumber.dig ((a.tf :: a.tb).map fun l => shW o P (z, l))], r.ext⟩ r.z [] (some z) r.lane).map (·.ck)
def partJ (low : W → U) (ar : Arch W X) (slack : Nat) (au vr : W) (a : JAsk W) : Option (JPart W) := do
  let r := a.r; let z := zero o
  guard ((P.off (.slot 106) || r.to.all fun y => V.s.has y.1.j) && (P.off (.slot 51) || a.tf.x == 0))
  let ck ← V.ckJ o P au vr a; let co (i : Nat) := o.H DomainTagNumber.sco [ck, o.num i]; let j := V.s.inn (co 0); let pk := (pakV o au vr j).pk o P
  let to := r.to ++ if rec1 a then [] else [(DefaultFormat.self o P V au vr (o.H DomainTagNumber.sco [ck, z, z, z, z]), r.chg, .replicate V.s.t z)]
  let l : List (Payee W × U) := to.zipIdx.map fun y => (⟨y.1.1, y.1.2.2, co (y.2 + 1), V.s.inner y.1.1.j⟩, y.1.2.1)
  let ls := l.map fun y => (y.1.a.pk, y.2.toNat, seed o y.1.r (V.s.fp o y.1.a) y.2 y.1.text (PS.hr o y.1.a.ek y.1.a.pk))
  let vs := (List.range (P.C * cellsJ P a - (r.ins.length + r.to.length + 1))).map fun i : Nat => (z, 0, o.H DomainTagNumber.sco [ck, o.num i, z, z])
  let (y, op) ← partH o { P with own := false } Hs Au low ar slack (fun y => pakV o au vr y.2)
    ⟨r.ins, (if rec1 a then [(pk, r.chg.toNat, V.s.seedC o vr j r.chg)] else []) ++ ls ++ vs, r.pub, r.cap.toNat, pk, [], r.ext⟩ ck a.seat a.inn (ls.zip a.tb) a.tf r.lane
  let p := (a.ws.map (y.1.bind o P ·)).getD y.1
  pure ⟨(p, y.2), (y.1.q.cells.take a.ws.toList.length).map (·.z, []) ++ op, l.map (·.1), ck, j, if rec1 a then p.q.hd.As.getLastD z else a.A⟩
def coinJ (ovk A : W) (y : Payee W) (x : Note W × Nat) : W := o.H DomainTagNumber.sm (ovk :: (match V with | .inl _ => [] | .inr X => [X.s.key o A 9 0]) ++ [V.s.fp o y.a, x.1.cm o, o.num x.2])
def paidJ (t : JPart W) : List (Payee W × Note W × Nat) := (t.p.1.q.outsAt P).filterMap fun x => (t.ys.find? (V.s.fits o x.1)).map (·, x)
/-- one entry a cell -/
def entsJ (vr : W) (t : JPart W) : List (List W) := let A := t.A; let es := (V.paidJ o P t).map fun y => V.entry o (V.s.key o vr 1 0) { t.p.1.q.hd with As := [A] } y.1 y.2.1 y.2.2
  es ++ (List.range (t.p.1.q.cells.length - es.length)).map fun i : Nat => V.filler fun k : Nat => o.H DomainTagNumber.sco [o.H DomainTagNumber.sco [t.ck, o.num i, o.num k], A]
def recJ (vr : W) (chg : U) (t : JPart W) : List W := t.p.1.q.fee.toList.flatMap fun f => V.s.ownRec o vr t.A f.2.1 f.2.2.1 t.j chg
/-- with the openings, to the range from lo: payee and coin of each note it pays into -/
def handJ (vr : W) (t : JPart W) (lo : Nat) : FReq W × List (Payee W × W) := let F := t.p.1.hand o P t.op lo
  (F, ((V.paidJ o P t).filter fun y => F.q.conds.any (·.nt == y.2.1)).map fun y => (y.1, V.coinJ o (V.s.key o vr 1 0) t.A y.1 y.2))
/-- Join, before any press: the memo has its shape and holds the own entries and record -/
def joinJ (au vr : W) (t : JPart W) (As : List W) (prev : Link W U Bool) (rc : List W) (es : List (List W)) (hs : List (FReq W)) : Option (Plan W × FReq W) := do
  let p := (← joinPart o P t.p As prev).withMemo (V.s.par o :: rc ++ (es.foldr (insBy o fun e => o.H DomainTagNumber.sc (V.s.ct e)) []).flatten)
  guard (rc.length == 2 && es.all (·.length == V.s.wide) && V.shape P p.q.hd && p.q.hd.memo.length ≤ 32768 && As.getLast? == some t.A &&
    (V.entsJ o P vr t).all es.contains && (V.chk o P t.ys au vr p.q).isSome)
  pure (p, askF p t.op hs)
end Vs
end LedgerRules.ChainCircuits
