import Nunatak.Engine.Proof.SimHop.Fill
/-! # Hop A2 at a joining: the records of a planted batch have one law

When a planted batch joins signing, the compact simulator makes its records from the batch's waiting values, which `fill`
draws by `plantKernel` at the batch's hidden seed; the engine with redrawn records draws the hidden values by `redrawFields`.
At that point the batch's old nonces have joined and every attempt of its plan has a record, so the two kernels read the same
pieces, and the slots that `plantKernel` sets to zero are slots that `ideal` does not read. This file states that the records
then have one law. -/
noncomputable section
namespace Nunatak.Engine.SimHop
open Classical Finset Function Common Nunatak.Protocol

/-- **The records of a planted batch at its joining have one law** under the two kernels, for a batch whose request the
compact simulator plants, whose old nonces lie at other names and have all joined signing, each attempt of whose plan has a
record, with the engine's seeds of each piece: the pieces that the corrupt party holds under the named keys, and the hidden
seeds that the compact simulator holds at the name and at the old names, with the same state of signing and index. -/
def SettleRecords : Prop := ∀ [EarlyRule] (F : Field₂) (M : EtaMac) (c : Corruption) (A : Mat) (s : Pair)
    (named : Party → ModPair) (Fpr : PairKey → Sid → Seed F M) (keys : Party → PairKey) (rq : Request) (sd : Sid)
    (seedP : Piece → Sid → Seed F M) (z : RState F M) (st : Protocol.State M) (ps : PState F M),
  Plants c rq →
  (∀ L, L ≠ hiddenPiece c rq.plan.roles → seedP L = knownOf Fpr keys rq L) →
  (∀ s', (s' = sd ∨ s' ∈ rq.plan.old.map (·.1)) → seedP (hiddenPiece c rq.plan.roles) s' = ps.hiddenAt c s') →
  ps.proto = st → ps.index = z.index →
  (∀ o ∈ rq.plan.old, ∃ i, ((o.1, o.2.val), i) ∈ z.index) →
  (∀ t < rq.plan.attempts.length, HasRecord ps.planted rq (rq.plan.placeOf t)) →
  (∀ x ∈ rq.plan.old, x.1 ≠ sd) →
  (redrawFields c A (truePiece c s named) seedP rq sd z st).map
      (fun ω => ideal c A (truePiece c s named) (seedsWith c rq.plan.roles sd seedP ω) rq sd z st) =
    (plantKernel c A named rq sd (knownOf Fpr keys rq) (ps.hiddenAt c) ps.planted
        (ps.heldX (hiddenPiece c rq.plan.roles)) (seedP (hiddenPiece c rq.plan.roles) sd)).map
      (fun ω => ideal c A (truePiece c s named) (seedsWith c rq.plan.roles sd seedP ω) rq sd z st)
end Nunatak.Engine.SimHop
