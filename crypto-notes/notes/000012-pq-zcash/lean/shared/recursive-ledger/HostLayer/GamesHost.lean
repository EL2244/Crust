import HostLayer.HostCore
import HostLayer.BlockBodyReading
import HostLayer.CachedCore
import LedgerRules.WireOrder
/-! The host core as the games' host. A header id is the document of its chain (true headers); notes come by the delivery box.
    Each call syncs the loaded disk to the chain (locator, View.cut, View.push), answers from the cache and writes it back. -/
namespace LedgerRules.HostCore
open LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist)
def idOf (ch : List (Blk W)) : Doc W := dl (dl dPack) ch
@[reducible] def sysG (N : Type) (nid : N → Doc W) (hit : (Acct → PK W) → Blk W → N → Bool) : Sys :=
  { I := Doc W, B := Blk W, K := Acct → PK W, N, Q := Unit, A := Unit, F := Unit, C := Unit, R := Unit, gen := .nil, tag _ := .nil
    scan _ _ := [], nid, hit, txids b := b.flatten.map (dHd ·.1.toHd), coins b := (b.flatten.map (·.1.coin)).filter (· ≠ 0)
    rid _ := .nil, ins _ := [], txid _ := none, coin _ := 0, till _ := 0, lives _ _ := true, may _ _ _ := true, rins _ := []
    build _ _ _ _ _ := none, prove _ _ _ _ _ _ := none, anc _ := .nil }
variable {N : Type} {nid : N → Doc W} {hit : (Acct → PK W) → Blk W → N → Bool}
variable (nid hit) in
/-- the view, the archive of its chain (state, leaves, roots, anchors), plan files with their last forms -/
structure Dk where
  v : View (sysG N nid hit)
  ar : Arch W (Hs.S W)
  eq : ar = arch o P Hs v.chain
  kept : List (Plan W × Pack W)
variable {o P Hs}
def Dk.new : Dk o P Hs nid hit := ⟨⟨.nil, #[], #[], [], [], [], [], #[]⟩, _, rfl, []⟩
def Dk.cut (d : Dk o P Hs nid hit) (f : Nat) : Dk o P Hs nid hit :=
  if h : d.v.chain.length ≤ f then ⟨d.v.cut f, d.ar, by simp [View.cut, Nat.sub_eq_zero_of_le h, d.eq], d.kept⟩ else ⟨d.v.cut f, _, rfl, d.kept⟩
def Dk.sync (k : Acct → PK W) (d : Dk o P Hs nid hit) : List (Blk W) → Dk o P Hs nid hit
  | [] => d.cut 0
  | b :: ch => if d.v.ids[ch.length]? = some (idOf (b :: ch)) then d.cut (ch.length + 1) else let e := d.sync k ch
      ⟨e.v.push k ⟨idOf (b :: ch), idOf ch, .nil, 0⟩ b, e.ar.push o P Hs b, by rw [e.eq]; rfl, e.kept⟩
def Dk.doc (d : Dk o P Hs nid hit) : Doc W := .list [d.v.tag, .list d.v.ids.toList, .list d.v.ancs.toList, idOf d.v.chain,
  dl (fun e => .list [nid e.x, .n e.born, .n e.dead]) d.v.box, dl (fun y => .cons y.1 (.n y.2)) d.v.mined,
  dl (fun y => .cons (.n y.1) (.n y.2)) d.v.coins, dl (fun y => .cons (dPlan y.1) (dPack y.2)) d.kept, dl (fun y : Nat => .n y) d.v.times.toList]
def Dk.setBox (d : Dk o P Hs nid hit) (box : List (Ent (sysG N nid hit))) : Dk o P Hs nid hit := ⟨{ d.v with box }, d.ar, d.eq, d.kept⟩
variable (o P Hs)
def mine (k : Acct → PK W) (ch : List (Blk W)) (x : Acct × Note W) : Bool := x.2.pk == (k x.1).pk o P && ch.any (·.leaves.contains (x.2.cm o))
def nid1 (x : Acct × Note W) : Doc W := .list [.n x.1.1, .n x.1.2, dNote x.2]
def hit1 (k : Acct → PK W) (b : Blk W) (x : Acct × Note W) : Bool := hitK o P Hs (k x.1) b x.2
def nid2 (x : Acct × W) : Doc W := .list [.n x.1.1, .n x.1.2, .w x.2]
abbrev D1 := Dk o P Hs nid1 (hit1 o P Hs)
abbrev D2 := Dk o P Hs (nid2 (W := W)) fun _ _ _ => false
variable {o P Hs}
/-- notes and flags on the disk; a known note is answered by its flag alone -/
def acc1 (k : Acct → PK W) (d : D1 o P Hs) (x : Acct × Note W) : Bool × D1 o P Hs :=
  let d := if d.v.box.any (nid1 ·.x = nid1 x) || !mine o P k d.v.chain x then d else d.setBox (learn k d.v.chain d.v.box x)
  (d.v.has (nid1 x), d)
/-- entries are (account, seal, length tested, first hit). A hit is a pointer, tested again; tr: 'no hit so far' is believed. -/
def acc2 (tr : Bool) (k : Acct → PK W) (d : D2 o P Hs) (x : Acct × Note W) : Bool × D2 o P Hs :=
  let ch := d.v.chain; let e := d.v.box.find? (·.x = (x.1, x.2.cm o))
  if e.any (fun e => (ch[ch.length - e.dead]?).any (hit1 o P Hs k · x)) || !mine o P k ch x then (false, d) else
  let lo := ((e.filter fun e => tr && e.dead = 0).map (·.born)).getD 0
  let h := first (S := sysG _ nid1 (hit1 o P Hs)) k x (ch.take (ch.length - lo))
  (h = 0, d.setBox (⟨(x.1, x.2.cm o), ch.length, if h = 0 then 0 else h + lo⟩ :: d.v.box.filter (·.x ≠ (x.1, x.2.cm o))))
/-- the design with free documents of packs and blocks, agg and mkBlk (the games' order, the wire order) -/
structure Alt (W : Type) where
  dP : Pack W → Doc W
  dB : Blk W → Doc W
  ag : List (Blk W) → AggOp → List (Pack W) → (Nat → W) → Option (Pack W × List (Stp W))
  mk' : List (Blk W) → List (Pack W) → Blk W
variable (o P Hs)
@[reducible] def Alt.core (a : Alt W) : Core W := { coreAt o P Hs (fun _ => 0) (arch o P Hs) with docPack := a.dP, docBlk := a.dB, agg := a.ag, mkBlk := a.mk' }
variable {o P Hs}
-- prove always recomputes the pack, and its lookup in kept can only return an equal one.
def cachedG (a : Alt W) (priv : Bool) (acc : (Acct → PK W) → Dk o P Hs nid hit → Acct × Note W → Bool × Dk o P Hs nid hit) : Cached (a.core o P Hs) :=
  let c (d : Dk o P Hs nid hit) := coreAt o P Hs (fun _ => 0) fun _ => d.ar
  { D := Dk o P Hs nid hit, d0 := .new, doc := Dk.doc
    accept k d ch _ x := acc k (d.sync k ch) x
    part k d ch q co := let d := d.sync k ch; ((c d).part k () d.v.chain q co).map fun r => (r.1, r.2.1, d)
    prove k d ch p sg hs fee dp co := let d := d.sync k ch; ((c d).prove k () d.v.chain p sg hs fee dp co).map fun r =>
      (((d.kept.map (·.2)).find? (· = (show Pack W from r.1))).getD r.1, r.2.1, if priv then { d with kept := (p, r.1) :: d.kept } else d)
    ask k d ch x pol e co := let d := d.sync k ch; ((c d).ask k () d.v.chain x pol e co).map fun r => (r.1, d)
    absorb k d ch _ := d.sync k ch }
variable (o P Hs)
def altG : Alt W := let c := core o P Hs fun _ => 0; ⟨c.docPack, c.docBlk, c.agg, c.mkBlk⟩
def altS : Alt W := let c := coreS o P Hs (fun _ => 0) (arch o P Hs); ⟨c.docPack, c.docBlk, c.agg, c.mkBlk⟩
def g1 : Cached (core o P Hs fun _ => 0) := cachedG (altG o P Hs) true acc1
def g2 (tr : Bool) : Cached (core o P Hs fun _ => 0) := cachedG (altG o P Hs) false (acc2 tr)
def s1 : Cached (coreS o P Hs (fun _ => 0) (arch o P Hs)) := cachedG (altS o P Hs) true acc1
def s2 (tr : Bool) : Cached (coreS o P Hs (fun _ => 0) (arch o P Hs)) := cachedG (altS o P Hs) false (acc2 tr)
end LedgerRules.HostCore
