import LedgerRules.Wallet
/-! Joint bundles, party by party (outside the games: Core.joint = false). The last party builds first: it grounds rho, draws
    the mask s_c, and hands the opening of its last cell to the first; each hands its own to the next; all exchange cell words. -/
namespace LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (Au : Auth)
/-- agreed before: first cell, actions and value balance of the bundle, chain length -/
structure Seat where
  (lo n tip : Nat)
  vbal : U
/-- q.pub is the party's own net (devices take vbal for the last party, 0 for the others). inn: the opening handed in (none for the last party); such a party has cap 0 and fills
    its cells. prev holds the opening to hand on; the number is the sum that must come in. -/
def part (low : W → U) (a : Arch W X) (slack : Nat) (ks : Acct → PK W) (q : Req (Note W) W) (z : W) (r : Seat) (inn : Option (Link W U Bool))
    (lane : W := zero o) : Option (Plan W × U) := do
  let n := a.views.length      -- the seat's tip is near the own tip; inputs lie under every anchor that may be named
  guard (n - slack ≤ r.tip && r.tip ≤ n && q.ins.all fun y => (a.find o P (P.ancAt (n - slack)) (y.2.cm o)).isSome)
  let dr (q : Req (Note W) W) := draft o { P with own := P.own && inn.isNone } (a.live o P Hs) ks ((r.tip - 1) / P.E) q (o.H DomainTagNumber.dig
    (z :: (val o).pk (.ofNat r.lo) (.ofNat r.n) (.ofNat r.tip) r.vbal :: inn.toList.map (·.cell (val o) P))) [] (inn.map (·.rho)) lane
  let y := wired q ((← dr q).shuffle o); let d ← dr y.1; let k := d.hd.n.toNat
  guard (r.n ≤ P.maxN && if inn.isNone then 0 < r.lo && r.lo * P.C + k == r.n else d.w == 0 && k % P.C == 0)
  let co (i : Nat) := o.H DomainTagNumber.co [d.ck, zero o, (val o).n (.ofNat i)]
  let l := y.2.filterMap fun i => (d.acts[i]?).join; let ls := chunks P.C (P.cells k) l
  let s := (inn.map (·.s)).getD (low (co 1))
  let cells := mkCells P co d.rho d.x1 (if inn.isNone then some (d.chg, co 0, d.w, d.cap) else none) 0
    (s - if r.lo = 0 then r.vbal else 0) (inn.isSome || d.hd.coin == 0) ls
  let tau := if l.all (!·.1.sp) then some (Au.au o (co 2)) else none; let au := tau.getD d.au
  let lks := cells.map (·.link o P au (.ofNat r.lo) (.ofNat (r.lo + cells.length)))
  pure (Plan.shut o ⟨{ d with hd.memo := [] }, ⟨{ d.hd with n := .ofNat r.n, vbal := r.vbal, As := lks.map (·.cell (val o) P) },
    r.lo, cells, [], tau⟩, au, co 2, ls.map (·.map (·.2.2)), ← lks.getLast?, r.lo == 0⟩, s)
def joinPart (y : Plan W × U) (As : List W) (prev : Link W U Bool) : Option (Plan W) :=
  let p := y.1; let hd := { p.q.hd with As }
  if (As.drop p.q.lo).take p.q.cells.length == p.q.hd.As && As.length == P.cells hd.n.toNat && prev.cell (val o) P == hd.prev o p.q.lo &&
    prev.s == y.2 && prev.owed == (p.q.lo != 0) && prev.rho == p.dr.rho then some { p with q.hd := hd, prev } else none
/-- A party's share of the body (its pairs; fee and cmF from the last) and the proofs of its cells. A peer's anchor n is taken
    only on the own chain and no deeper than the policy's at the seat's tip, whatever the inputs. -/
def provePart (a : Arch W X) (r : Seat) (nk : Nat → W) (p : Plan W) (sig : List (Row W U Bool)) (fee n : Nat) :
    Option (Body W × List (Stp W)) := do
  guard (P.ancAt r.tip ≤ n && fee < UInt64.size)
  let an ← a.ancs[n]?
  let ws ← p.wits o P nk an (a.find o P n) (Hs.build o (a.views.take n)) sig
  let b := p.body o P Hs (P.x an.n) fee ws; let b := { b with pairs := b.pairs.take (p.q.hd.n.toNat - p.q.lo * P.C) }
  let f := { b with pairs := List.replicate (p.q.lo * P.C) (zero o, zero o) ++ b.pairs }
  guard ((ws.zipIdx p.q.lo).all fun (w, k) => (w.1.pos.all fun y => !y.sp || a.live o P Hs (y.mkk (val o) P)) &&
    (R o P Hs box (.v (f.vpub o P (an.word o P) k)) (.v [] w.1)).isSome)
  pure (b, (ws.zipIdx p.q.lo).flatMap fun (w, k) =>
    [.own (.v (f.vpub o P (an.word o P) k)) (.v [] w.1), .own (.s (f.spub o P k)) (.s w.2)])
def joinBody (l : List (Body W)) : Option (Body W) := l.getLast?.map ({ · with pairs := l.flatMap (·.pairs) })
end LedgerRules.ChainCircuits
