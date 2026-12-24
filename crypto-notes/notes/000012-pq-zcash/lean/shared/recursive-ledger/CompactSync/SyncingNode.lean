import CompactSync.ReplaceableStamps
import LedgerRules.LanePort
/-! The syncing node: depth, form and caps first, then file, then the lane, in one all-or-nothing step. -/
namespace LedgerRules.ChainCircuits
variable (o : Ops W4) (P : Par) (Hs : Hist) (L : Lim) (Lb : LaneB W4) (Ck : StmTop W4 × Bytes → Bool)
def falls : List W4 → Nat | a :: b :: l => (if o.lt a b then 0 else 1) + falls (b :: l) | _ => 0
/-- the live size limit; as many digests as sorted runs allow; default cuts only -/
def tightC (g n : Nat) (G : GrpC) (x : Bytes) : Bool := ((cblkC P).parse x).any fun y =>
  x.length ≤ L.body + 4 + 2 * y.ix.length + 32 * y.ds.length && y.ds.length ≤ y.txs.length && (y.txs.isEmpty || falls o (y.txs.map (·.m o P)) < y.ds.length) &&
  (y.txs.zip y.ix).all fun z => G[z.2]?.any (·.1 == cutOf P g n z.1.x.toNat)
/-- oldest first: third header word, lane bytes, block -/
def lanes : Lb.S → Nat → List ((W4 × Bytes) × Blk W4 × List Mint) → Option Lb.S
  | l, _, [] => some l
  | l, n, x :: r => if Lb.word x.1.2 = x.1.1 then (Lb.block l n x.1.2 (x.2.1.heads o P) x.2.2).toOption.bind (lanes · (n + 1) r) else none
/-- deep = best header's chain length less the reorg limit; cap = the branch's cell cap for whole stamps (Ck holds the cap of compact proofs); none condemns nothing -/
def fileN (deep g cap : Nat) (G : GrpC) (s : St W4 (Hs.S W4) × Lb.S) (xs : List (EntC × W4 × Bytes)) : Option (OutC Hs lane_ × Lb.S) :=
  if xs.length ≤ P.E && xs.zipIdx.all fun x => !x.1.1.2.1 || (s.1.n + x.2 < deep && tightC o P L g (s.1.n + x.2) G x.1.1.2.2) then
    (file o P Hs L lane_ Ck G (s.1, ()) (xs.map (·.1))).toOption.bind fun r =>
      if r.ch.length = xs.length && (r.asked.drop G.length).all (·.1.cells.length ≤ cap) then (lanes o P Lb s.2 s.1.n ((xs.map (·.2)).zip r.ch.reverse)).map (r, ·) else none
  else none
end LedgerRules.ChainCircuits
