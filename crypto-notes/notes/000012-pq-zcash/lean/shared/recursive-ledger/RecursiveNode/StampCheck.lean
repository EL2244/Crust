import LedgerRules.NodeStampCheck
/-! The node's check of a stamp. A cell: D, f, g (the node's), cc (evidence). -/
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open LedgerRules.ChainCircuits CompiledCircuits List
structure Ce where (D f g cc : W4)
variable (o : Ops W4) (g : Rgy) (blk : Bool) (a : W4) (bs : List (List Ce)) (ev : Bytes)
def Ce.l (x : Ce) : Safe.Call W4 := (1050, [x.g, x.cc])
def Ce.p (x : Ce) : Safe.Call W4 := (1051, [x.f, x.cc])
def lvE (b : List Ce) : List W4 := b.flatMap fun x => [x.D, o.H 1050 x.l.2]
/-- paid form: a bundle's leaves, then its R words, one element each -/
def wsE : List (List W4) := bs.flatMap fun b => lvE o b :: b.map fun x => [o.H 1051 x.p.2]
def formE (ws : List (List W4)) : Bool := !bs.isEmpty && bs.all (!·.isEmpty) && a != zero o && !ws.flatten.contains (zero o) && ws.flatten.Nodup && (bs.flatten.flatMap fun x => [x.D, x.f]).Nodup && bs.flatten.length ≤ 4095 && ev.length == if blk then g.blk else g.pool
def trE (ws : List (List W4)) := parts o 8189 [ws.map fun l => (full o false l).1]
def StampCellCheck.as (i : Nat) : Rgy := { g with top := i, rk := g.rk - 1 }
def paidE (Vf : Nat → Nat → Leaf.Dg → Bytes → Bool) : Bool := let ws := wsE o bs; let h := if blk then g else StampCellCheck.as g 7
  formE o g blk a bs ev ws && Vf h.top (h.rk + 2) (digest o h true a [[(trE o ws).1]] ev) ev
/-- riding form, pool only: one bundle, id 11; Ver x = cc opens and both rows verify -/
def rideE (Ver : Ce → Bool) (Vf : Nat → Nat → Leaf.Dg → Bytes → Bool) (b : List Ce) : Bool :=
  formE o g false a [b] ev [lvE o b] && b.all Ver && Vf 11 (g.rk - 1 + 2) (digest o (StampCellCheck.as g 11) true a [lvE o b] ev) ev
end LedgerRules.RecursiveRows.RecursiveSoundness
