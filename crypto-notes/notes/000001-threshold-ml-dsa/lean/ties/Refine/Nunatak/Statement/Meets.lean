import Refine.Nunatak.Statement.Total
/-!
# The laws of the engine's outside calls ask for no more than Defined

Outside calls that return with values in their ranges, whose streams hold draws that are no nodes, whose coin from a stream is the first such draw, and whose
weights on each input are prefixes of one sequence, which for the first coin begins with the head of the chain (Defined), meet the laws
of Statement.EngineValues. The seeds are one function of the key and the name. One table of oracles serves all batches at
once: it gives the names, coins and weights for every plan, the digests of each name under the plan of that name, and the MACs
of each key of a link under the plan of that key.
-/
namespace Refine.Nunatak.Engine
open Common _root_.Nunatak _root_.Nunatak.Engine

/-- **The laws are met**, where atName gives the plan of each name and atKey the plan of each key of a link. -/
def LawsMet : Prop := ∀ [nunatak.Ext], Defined →
  (∃ seed : Bytes → Sid → Seed gfField etaMac, ∀ key, Seeded key (seed key)) ∧
  ∀ (tr : Bytes) (atName : Sid → Plan) (atKey : B32 → Plan), (∀ s, (atName s).Ok) → (∀ k, (atKey k).Ok) →
    ∃ g : (z : Call gfField etaMac) → z.Reply, (∀ p : Plan, Answers tr p g) ∧ (∀ s, Digests (atName s) s g) ∧
      ∀ k, SealsOne (atKey k) k g ∧ SealsTwo (atKey k) k g

end Refine.Nunatak.Engine
