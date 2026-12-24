import RecursiveNode.StatementTree
import LedgerRules.NodeStampCheck
/-! The recursive design, the node's check of a stamp on open words, side bytes and the object. Ver = W's native check of a cell's rows (gives kw); Vf = the proof's verifier and the decider. -/
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open LedgerRules.ChainCircuits CompiledCircuits List
/-- g.n, nb = header words in the pool, in blocks; row = bytes of a cell's rows -/
structure RgPool extends Rgy where
  (nb row : Nat)
  uni : Bool
  up : Nat := 2   -- ranks from the pool to the seal (the hash-signer registry: 1)
def le (b : Bytes) : Nat := b.foldr (fun x s => x.toNat + 256 * s) 0
def cut : Nat → Bytes → Option (List Bytes)
  | 0, b => if b.isEmpty then some [] else none
  | n + 1, a :: b :: c :: d :: r => let k := le [a, b, c, d]; let y := r.take k; if y.length = k then (cut n (r.drop k)).map (y :: ·) else none
  | _, _ => none
/-- u32 length and bytes a cell; nothing at all iff all are empty -/
def sides (n : Nat) (b : Bytes) : Option (List Bytes) := if b.isEmpty then some (replicate n []) else (cut n b).filter (·.any (!·.isEmpty))
def odds : List W4 → List W4
  | _ :: f :: r => f :: odds r
  | _ => []
variable (o : Ops W4) (P : Par) (g : RgPool) (Ver : W4 → Bytes → Option W4) (blk : Bool) (a : W4) (ws : List (List W4)) (sd ev : Bytes)
def kwOf (f : W4) (y : Bytes) : Option (Option W4) := if y.isEmpty && !g.uni then some none else if blk then (if y.length = 32 then some (some (.ofNat (le y))) else none) else if y.length = g.row then (Ver f y).map some else none
def tabl : List W4 → List Bytes → Option (List (W4 × Option W4))
  | f :: l, y :: r => (kwOf g Ver blk f y).bind fun k => (tabl l r).map ((f, k) :: ·)
  | _, _ => some []
def msk (t : List (W4 × Option W4)) : List W4 → List W4
  | d :: f :: r => d :: (match (t.lookup f).join with | some k => o.H 1050 [f, k] | none => f) :: msk t r
  | l => l
variable (t : List (W4 × Option W4))
def evOf (l : List (StStep W4)) (au : List (List W4 × List (Rb W4)) := []) : Ev W4 := ⟨[ws.map fun b => (full o false (msk o t b)).1], a, fun y => (t.lookup (itemS (val o) y)).join, if blk then t.filterMap fun x => x.2.map (x.1, ·) else [], l, au⟩
def id2 : Nat := if blk then g.top else if ws.length = 1 then 11 else 7
def len2 : Nat := if blk then g.nb else g.n
def hdr2 : Nat → TowerField.K := let h := BitVec.ofNat 64 (id2 g blk ws) :: BitVec.ofNat 64 (g.rk + 1 + g.up * blk.toNat) :: g.key.l ++ (encW (o.H DomainTagNumber.it [((evOf o blk a ws t []).tr o 4094).1, a])).l
  let m := (h ++ (range (len2 g blk - 10)).map fun i => BitVec.ofNat 64 (wd ⟨ev.toArray⟩ i)).toArray; (m.getD · 0)
def formMask : Bool := let r := (evOf o blk a ws t []).dr; let w := ws.flatMap (msk o t) ++ r.map fun x => o.H 1051 [x.1, x.2]
  ws.length ≤ 4095 && r.length ≤ 4095 && !ws.isEmpty && ws.all (fun l => !l.isEmpty && l.length % 2 == 0) && a != zero o && ev.length == (if blk then g.blk else g.pool) && !w.contains (zero o) && w.Nodup && (ws.flatMap odds).Nodup
/-- the table of kw, if the form is right -/
def readTable : Option (List (W4 × Option W4)) := ((sides (ws.flatten.length / 2) sd).bind (tabl g Ver blk (ws.flatMap odds))).filter fun t => formMask o g blk a ws ev t
def nodePub (Vf : Nat → Nat → Leaf.Dg → Bytes → Bool) (p : Pack W4) : Option (List (W4 × Option W4)) := let a := anc o p; let ws := opens o P p
  (readTable o g Ver blk a ws sd ev).filter fun t => p.all (·.2.2 == a) && Vf (id2 g blk ws) (g.rk + 1 + g.up * blk.toNat) (FrameRows.kh fB 0 (len2 g blk) (hdr2 o g blk a ws ev t) g.ka) ev
end LedgerRules.RecursiveRows.RecursiveSoundness
