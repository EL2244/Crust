import ByteInstance.WireNet
import HostLayer.HostCore
/-! The host core's view of a Net. Pure. -/
variable [WalletNet.Prims]
namespace WalletNet
open LedgerRules
variable (n : Net)
abbrev Sigs := List (W × W) × ByteArray      -- box pairs, and the signer's bytes
/-- memo = nonce, then entries of equal width: tag, masked (is change, note); padded with coins -/
def entry (key z : W) (i : Nat) (pt : List W) : List W :=
  hh "tag" [key, z, .ofNat i] :: pt.zipIdx.map fun (x, k) => x.xor (hh "mask" [key, z, .ofNat i, .ofNat k])
def wide : Nat := 6
def readMemo (keys : List W) (h : Head W) : List (Nat × n.c.Note) :=
  match h.memo with
  | [] => []
  | z :: r => (List.range (r.length / (wide + 1))).flatMap fun i =>
    let e := (r.drop (i * (wide + 1))).take (wide + 1)
    keys.zipIdx.filterMap fun (key, j) => do
      guard (e.head? == some (hh "tag" [key, z, .ofNat i]))
      let (b, _) ← (Cod.get : Rd ByteArray) (ofWords ((entry key z i e.tail).tail)) 0
      let (c, m) : Bool × n.c.Note ← dec b
      pure (j, if c then n.c.atFee m h.fee else m)

structure Pend where
  (rid : W) (plan : n.c.Plan) (sg : Sigs) (fee : Nat)
  (first : Option Nat)       -- anchor of the first form released
  (joint : Bool)             -- a share of a joint bundle: proved again only with the peer
abbrev Keys := List (n.c.PK × W)
def keyF (ks : Keys n) : Acct → n.c.PK := fun a => (n.keyAt ks a.2).getD (n.c.pak default 0)
/-- a request: the model's, the memo as a function of the notes made, the plan file's other fields -/
structure Rq where (q : Req n.c.Note W) (lane : Option W) (memo : n.c.Plan → List W) (file : n.c.Plan → Pend n)
/-- the model's build: draft, shuffle, inputs in wire order, draft again, close; then the memo -/
def mkPlan (a : n.c.Disk) (ks : Keys n) (ch : List n.c.Blk) (r : Rq n) (co : W) : Req n.c.Note W × Option (List W × n.c.Plan × List Nat) :=
  let (q, ord) := ((n.c.part (keyF n ks) a ch r.q fun i => prg co (2 * i)).map fun x => n.wired r.q (n.shuffle x.1)).getD (r.q, [])
  let build (q : Req n.c.Note W) := do n.c.join (r.lane.elim id n.setLane (← n.c.part (keyF n ks) a ch q fun i => prg co (2 * i)).1) [] ord
  (q, do let p0 ← build q; let memo := r.memo p0; let p1 ← build { q with memo }
         guard (enc (n.c.made p1 0) == enc (n.c.made p0 0)); pure (memo, p1, ord))
def diskKey (ks : Keys n) : W := hh "disk" [b3 (enc ks)]
@[reducible] def sysOf : HostCore.Sys where
  I := W; B := n.c.Blk; K := Keys n; N := Nat × n.c.Note; Q := Pend n; A := n.c.Disk; F := n.c.Pack × Steps n.c; C := W; R := Rq n
  gen := initId
  tag ks := hh "tag" [diskKey n ks, b3 (enc n.reader)]
  scan ks := n.scanB (n.keyAt ks) (match ks.head?.bind fun k => n.scanS.map (· k) with | some f => f | none => fun x => readMemo n (ks.map (·.2)) (n.c.head x))
  nid x := n.c.nid x.2
  hit ks b x := (n.keyAt ks x.1).any (n.hit · b x.2)
  txids b := (n.c.txs b).map (n.c.head · |>.txid)
  coins b := ((n.c.txs b).map (n.c.head · |>.ext.coin)).filter (· != 0)
  rid q := hh "rid" [q.rid, (n.reads q.plan).2.1]
  ins q := (n.reads q.plan).1; txid q := some (n.reads q.plan).2.1; coin q := (n.reads q.plan).2.2.1; till q := (n.reads q.plan).2.2.2
  lives q l := (n.cur q.plan l || !n.hi l) && n.lives q.plan l
  may q l a := n.cur q.plan l && n.may q.plan a q.first && a ≤ l && (n.retry l (a, true) false).isNone && (q.first.isSome || a ≤ n.ancAt l)
  rins r := r.q.ins.map (n.c.nid ·.2)
  build a ks ch r co := (mkPlan n a ks ch r co).2.map fun x => { r.file x.2.1 with plan := x.2.1 }
  prove a ks ch q an co := if q.joint then n.share (keyF n ks) ch q.plan q.fee an else (n.c.prove (keyF n ks) a ch q.plan q.sg.1 [] q.fee (ch.length - an) (prg co)).map fun x => (x.1, x.2.1)
  anc w := n.ancOf w.1
end WalletNet
