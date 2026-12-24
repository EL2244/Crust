import LedgerRules.LaneRowChains
import LedgerRules.LaneSigner
/-! For the network run: the lane's parameters, wallet and miner.
    Key derivation uses SHA-256; alg 1 is SLH-DSA-SHA2-128f, alg 0 a hash lock; single-key addresses only. -/
namespace LedgerRules.ChainCircuits.TransparentLane
open _root_.Lane
/-- primitives -/
structure Prim where
  id : Nat
  v0 : Nat := 2 ^ 13      -- least mint
  wait : Nat := 100       -- blocks that a coinbase output waits
  H : Nat → List W4 → W4 := shaH id
  sha : Bytes → Bytes := sha256
  keygen : Bytes → Bytes → Bytes := StatelessSigner.keygen
  sign : (ss prf pk ctx msg rnd : Bytes) → Bytes := StatelessSigner.sign
  verify : (pk ctx msg sg : Bytes) → Bool := StatelessSigner.verify
variable (net : Prim)
def hN (t : Nat) (l : List Nat) : Nat := (net.H (216 + t) (l.map .ofNat)).toNat
def lctx : Bytes := "lane".toUTF8.toList ++ Codec.toLE 4 net.id
/-- must: fixed payees of the coinbase; one mint kind -/
def cfNet (sub : Nat) (must : List (Out Nat)) : Cf W4 Bytes :=
  { P := { h := hB net.H fun _ => true, num := id, isLock := (· == 0), wait := net.wait, sub := fun _ => sub
           vf := fun _ a k m e => if a == 0 then e.length == 32 && Codec.ofLE (net.sha e) == k else a == 1 && net.verify (Codec.toLE 32 k) (lctx net) (Codec.toLE 32 m) e
           must := fun _ => must, D := 8192 }
    up := W4.toNat, dn := W4.ofNat, branch := fun _ => 1, word := wordM net.H, dec := decB net.H fun _ => 1 }
def cutG (lb : Bytes) : Bytes × Nat × Nat := let n := lb.length - 64; (lb.take n, Codec.ofLE ((lb.drop n).take 32), Codec.ofLE (lb.drop (n + 32)))
/-- The lane of the run -/
def laneNet (o : Ops W4) (c : Cf W4 Bytes) : LaneB W4 := laneG o c cutG (fun w g => net.H 257 [w, .ofNat g.1, .ofNat g.2]) (capB net.v0)
/-! Device: from the seed. Host: pk and kt (from vr). -/
def sec (seed label i : Nat) : Bytes := (Codec.toLE 32 (hN net 84 [seed, label, 1, i])).take 16
def pkOf (seed label : Nat) : Nat := Codec.ofLE (net.keygen (sec net seed label 0) (sec net seed label 2))
def leafOf (pk : Nat) : _root_.Lane.Leaf Nat := ⟨1, hN net 4 [1, pk], 0⟩
def rhoOf (pk : Nat) : Nat := hN net 2 [1, (leafOf net pk).kr, 0]
def twk (pk kt d : Nat) : Nat := hN net 85 [kt, d, rhoOf net pk]
def addr (pk kt d v : Nat) : Out Nat := ⟨0, v, d, hN net 1 [rhoOf net pk, twk net pk kt d]⟩
/-- the mint rows (d + 2^96 kind, id, k, v) of a block, for found -/
def mintRows (c : Cf W4 Bytes) (lb : Bytes) (hs : List (LHead W4)) : List (Nat × Nat × W4 × U) :=
  (rows1 c ((cutG lb).1, hs, [])).map fun m => (m.2.d + 2 ^ 96 * m.2.kind, m.1, .ofNat m.2.w, .ofNat m.2.v)
/-- vr: pass the lane root key o vr 7 0. (bl, nk, rcm) of the mint address d: k = kOf rcm (pk of (H_ak(avk, bl), nk)); a restore recomputes k from each row's d -/
def mintKeys (vr : W4) (d : Nat) : W4 × W4 × W4 := let f (i : Nat) := net.H 302 [vr, .ofNat 1, .ofNat d, .ofNat i]; (f 0, f 1, f 2)
def mint (k : W4) (d v : Nat) : Out Nat := ⟨1, v, d, k.toNat⟩
def own (pk kt : Nat) (e : Ent Nat) : Bool := e.w == (addr net pk kt e.d e.v).w
def coins (pk kt : Nat) (s : _root_.Lane.St Nat) := s.U.filter fun e => own net pk kt e && (!e.cb || e.ht + net.wait ≤ s.ht)
/-- es = []: a draft that spends no entry (exp must lie in (0, height + 8192]). The head takes digest and id. memo: 0, or memoW of bytes that travel with the section. -/
def draft (pk kt : Nat) (es : List (Ent Nat)) (outs : List (Out Nat)) (exp : Nat) (memo := 0) : Sec Bytes :=
  ⟨vE es, exp, memo, es.map fun e => ⟨e.id, twk net pk kt e.d, leafOf net pk, [], [⟨[], 1, pk, []⟩]⟩, outs⟩
def Sec.head (x : Sec Bytes) (c : Cf W4 Bytes) : W4 × Nat := (.ofNat ((x.dig c).getD 0), (x.ins.map (·.id)).headD 0)
/-- The lane press: m = txid, or the digest with no bundle. Screen: vin, kept, the other outputs, rest. Then one signature. -/
def signSec (c : Cf W4 Bytes) (seed label kt y : Nat) (x : Sec Bytes) (m : W4) (vbal : Int) (rnd : Bytes) : (Nat × Nat × List (Out Nat) × Int) × Sec Bytes :=
  let pk := pkOf net seed label; let mu := (hMu c.P (x.tx c y m vbal 0).eff).getD 0; let (kp, ot) := x.outs.partition fun q => q == addr net pk kt q.d q.v
  let sg := if x.ins.any (·.tris.any (·.alg == 1)) then net.sign (sec net seed label 0) (sec net seed label 1) (Codec.toLE 32 pk) (lctx net) (Codec.toLE 32 (hN net 11 [mu, rhoOf net pk])) rnd else []
  ((x.vin, vO kp, ot, x.vin + vbal - vO x.outs), { x with ins := x.ins.map fun i => { i with tris := i.tris.map fun q => { q with ev := sg } } })
/-- Pool admission, one at a time, on the state u left by what is already admitted. -/
def admit (c : Cf W4 Bytes) (u : _root_.Lane.St Nat) (h : Option (LHead W4)) (x : Option (Sec Bytes)) : Option (_root_.Lane.St Nat) := match h, x with
  | some h, some x => if (h.dig, h.id) == x.head c then _root_.Lane.apply c.P u (x.tx c u.ht h.txid h.vbal h.fee) else none
  | some h, none => if h.dig == .z && h.id == 0 && h.vbal == 0 then _root_.Lane.apply c.P u (nil.tx c u.ht h.txid 0 h.fee) else none
  | none, some x => if x.ins.isEmpty then none else _root_.Lane.apply c.P u (x.tx c u.ht (x.head c).1 0 0)
  | none, none => none
/-- The miner: heads in block order with their sections, free sections in any order, its own output for a value. Gives lane bytes and mints. -/
def mine (o : Ops W4) (c : Cf W4 Bytes) (s : (laneNet net o c).S) (n : Nat) (hs : List (LHead W4 × Option (Sec Bytes))) (fr : List (Sec Bytes)) (pay : Nat → Out Nat)
    (extra := 0) (memos : List Bytes := []) : Option (Bytes × List Mint) := do
  let u : _root_.Lane.St Nat := s.1; let mu (x : Sec Bytes) := (hMu c.P (x.tx c u.ht (x.head c).1 0 0).eff).getD 0
  let b : Wire Bytes := ⟨hs.map (·.2), ((fr.map fun x => (mu x, x)).mergeSort (·.1 ≤ ·.1)).map (·.2), u.ht, extra, [], 0, 0⟩
  let l := txs c b (hs.map (·.1)); let z ← ready c.P l.length u l
  let v := c.P.sub u.ht + z.2.fees - vO (c.P.must u.ht)
  let cb := c.P.must u.ht ++ if v = 0 then [] else [pay v]; let t ← close c.P z.2 cb extra
  let mm ← (((b.tied.filterMap id ++ b.free).map (·.memo)).filter (· != 0)).mapM fun d => memos.find? (memoW net.H · == d)
  let lb := wireM.enc ({ b with cb, cnt := t.B, st := ← stDig c t }, mm); let y : LBlk W4 := (lb, hs.map (·.1), [])
  pure (lb ++ Codec.toLE 32 (← gNext c s.2.1 n (rows1 c y)) ++ Codec.toLE 32 (← gNext c s.2.2 n (rows0 c y)), (reads c).owed y)
open Codec in
def entC : Codec (Ent Nat) := ((le 32).prod ((le 8).prod ((le 12).prod ((le 32).prod ((le 4).prod bool))))).map
  (fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩) (fun e => (e.id, e.v, e.d, e.w, e.ht, e.cb)) fun _ _ => rfl
open Codec in
/-- what a joiner fetches: (U, seen); St.mints is a ghost log that no rule reads -/
def snapC : Codec (List (Ent Nat) × List (Nat × Nat)) := (list 4 entC).prod (list 4 ((le 32).prod (le 4)))
/-- A joiner takes entries and kept mu from a peer and tests them on the last block's lane bytes (bound by the header). -/
def join (o : Ops W4) (c : Cf W4 Bytes) (lb : Bytes) (U : List (Ent Nat)) (seen : List (Nat × Nat)) : Option (laneNet net o c).S := do
  let b ← c.dec (cutG lb).1; let u : _root_.Lane.St Nat := ⟨U, b.cnt, 0, seen, b.y + 1, []⟩
  if stDig c u == some b.st then some (u, (cutG lb).2) else none
end LedgerRules.ChainCircuits.TransparentLane
