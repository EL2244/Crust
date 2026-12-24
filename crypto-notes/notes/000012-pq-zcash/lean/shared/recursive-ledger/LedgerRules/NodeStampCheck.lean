import LedgerRules.RecursiveNodeFrame
import LedgerRules.WireForms
/-! The recursive back end, the node's check of a stamp (one part), on a pack and the evidence bytes. Vf = the verifier and the decider, on (id, rank, header digest, bytes). -/
namespace LedgerRules.RecursiveRows
open LedgerRules.ChainCircuits CompiledCircuits List
/-- registry key, header key; header words; rank of the leaves; bytes in the pool and in blocks; id of the seal -/
structure Rgy where
  (key ka : Leaf.Dg)
  (n rk pool blk top : Nat)
variable (o : Ops W4) (P : Par) (g : Rgy) (blk : Bool) (a : W4) (ws : List (List W4)) (ev : Bytes)
def tree1 : W4 := (parts o 4094 [ws.map fun l => (full o false l).1]).1
def idOf : Nat := if blk then g.top else if ws.length = 1 then 11 else 7
/-- id, rank, key, root, then the accumulator: the first words of the bytes -/
def hdr (i : Nat) : TowerField.K := (BitVec.ofNat 64 (idOf g blk ws) :: BitVec.ofNat 64 (g.rk + 1 + blk.toNat) :: g.key.l ++ (encW (o.H DomainTagNumber.it [tree1 o ws, a])).l).getD i (.ofNat 64 (wd ⟨ev.toArray⟩ (i - 10)))
def fB (t l fl : Nat) (k p q : Leaf.Dg) : Leaf.Dg := encW (ByteBridge.cmp ⟨Leaf.n64 t⟩ ⟨Leaf.n64 (l + 2 ^ 32 * fl)⟩ (decW k) (decW p) (decW q))
theorem fB_eq : fB = FrameRows.fV realC := by funext t l f k p q; exact ByteBridge.cmp_eq ..
def digest : Leaf.Dg := let m := ((range g.n).map (hdr o g blk a ws ev)).toArray; FrameRows.kh fB 0 g.n (m.getD · 0) g.ka
def form : Bool := !ws.isEmpty && ws.all (fun l => !l.isEmpty && l.length % 2 == 0) && a != zero o && !ws.flatten.contains (zero o) && ws.flatten.Nodup && ws.length ≤ 4095 &&
  ev.length == if blk then g.blk else g.pool
/-- the open words of a pack: D, itemS, D, .. for each body -/
def opens (p : Pack W4) : List (List W4) := p.map fun y => ((y.1.facts o P y.2.2).map (word o)).map fun c => o.H c.1 c.2
def anc (p : Pack W4) : W4 := (p.map (·.2.2)).headD (zero o)
def nodeR (Vf : Nat → Nat → Leaf.Dg → Bytes → Bool) (p : Pack W4) : Bool := let a := anc o p; let ws := opens o P p
  p.all (·.2.2 == a) && form o g blk a ws ev && Vf (idOf g blk ws) (g.rk + 1 + blk.toNat) (digest o g blk a ws ev) ev
/-- the stamps of accepted blocks: height, pack, evidence -/
def stamps (Pt : Nat → Par) : List Bytes → List (Blk W4 × β) → List (Nat × Pack W4 × Bytes)
  | x :: xs, l :: r => (l.1.zip (evs (Pt r.length) x)).map (r.length, ·) ++ stamps Pt xs r
  | _, _ => []
end LedgerRules.RecursiveRows
