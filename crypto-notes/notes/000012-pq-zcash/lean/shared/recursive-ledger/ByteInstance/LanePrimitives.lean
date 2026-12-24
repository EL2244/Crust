import ByteInstance.WordsBlake3
import LedgerRules.LaneLightHost
import LedgerRules.LaneKeysPress
import LedgerRules.LaneEntryTree
/-! The lane with fixed primitives: empty state, sections. -/
variable [WalletNet.Prims]
namespace WalletNet.FixedLane
open LedgerRules LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane
def ba (b : Bytes) : ByteArray := ⟨b.toArray⟩
def ver (pk x m s : Bytes) : Bool := StatelessSigner.verify pk x m s
def shaT (t : Nat) (l : List W) : W := shaH 1 t l
def keygenT (s p : Bytes) : Bytes := StatelessSigner.keygen s p
def signT (s f pk x m r : Bytes) : Bytes := StatelessSigner.sign s f pk x m r
def prim : Prim := { id := 1, v0 := 8192, H := shaT, keygen := keygenT, sign := signT, verify := ver }
def decM (b : Bytes) : Option (Wire Bytes) := decB prim.H (fun _ => 1) b
def wordK (b : Bytes) : W := wordM prim.H b
def br (y : Nat) : Nat := Prims.br y
def sub : Nat := 50000
def cz : Cf W Bytes := let c := cfNet prim sub [addr prim 1 1 1 2000]
  { c with branch := br, dec := decM, word := wordK }
cod Lane.Ent Nat
cod Lane.Out Nat
abbrev S := Lane.St Nat × (Nat × Nat) × Tr × Tr      -- the fields U and seen are empty
abbrev SS := (Lane.St Nat × Nat × Nat) × Tr × Tr
def up (s : S) : SS := ((s.1, s.2.1), s.2.2)
/-- the model's state -/
def full (s : S) : Lane.St Nat := { s.1 with U := s.2.2.1.list [], seen := (s.2.2.2.list []).map fun e => (e.w, e.ht) }
def ofFull (u : Lane.St Nat) (g : Nat × Nat) : S := ({ u with U := [], seen := [], mints := [] }, g, .of cz u.U, .of cz (u.seen.map kept))
def start : S := ofFull .empty (0, 0)
/-- The transparent pool (the lane) on these primitives. -/
def lane (o : Ops W) : LaneB W := laneT prim o cz
abbrev Sc := Sec Bytes
instance : Cod Sc := ⟨fun x => Cod.put (ba (TransparentLane.secC.enc x)), fun b i => (Cod.get b i).bind fun (x : ByteArray × Nat) => (TransparentLane.secC.parse x.1.toList).map (·, x.2)⟩
/-- sections by plan key -/
def getRaw (k : W) : Option (Sc × ByteArray) := Prims.getRaw k
def get (k : W) : Option Sc := (getRaw k).map (·.1)
def wire (lb : ByteArray) : Option (Wire Bytes) := decM (cutG lb.toList).1
def ds (lb : ByteArray) : List Nat := ((wire lb).map fun b => (((b.tied.filterMap id ++ b.free).flatMap (·.outs) ++ b.cb).filter (·.kind != 0)).map fun q => q.d + 2 ^ 96 * q.kind).getD []
/-- relay rule: small, no clear memo, and the form that a block's decoder asks -/
def small (x : Sc) : Bool := x.ins.length ≤ 16 && (x.ins.map (max 1 ·.leaf.th)).sum ≤ 48 && x.outs.length ≤ 12 && (x.ins.all fun i =>  (i.tris.map (·.ev.length)).sum ≤ 17088 * max 1 i.leaf.th) &&
  (decB prim.H (fun _ => 1) (wireM.enc (⟨[], [x], 0, 0, [], 0, 0⟩, []))).any (capB prim.v0 · 0 0)
def planKey (co chg : W) (coin : Nat) (pub : Int) (l : Nat) : W := hh "plan" [co, chg, .ofNat coin, .ofNat pub.natAbs, .ofNat l]
end WalletNet.FixedLane
