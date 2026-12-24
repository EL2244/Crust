import Refine.Frazil.Statement.Batch
import Refine.Frazil.Statement.Keygen
import Refine.SeedEngine.Statement.Draw
/-! # The premises on runs can be met

The runs of these claims are written by hand. No claim says that the engine reaches them. -/
noncomputable section
namespace Refine.Frazil
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine
/-- **Outside calls.** Each cipher has calls that meet Real, and on which the engine's call to_line returns. -/
def RealMet : Prop := Words64 → ∀ aes, ∃ X : Ext, Real X aes ∧ SeedEngine.Batch.Aligns X.toSeedEngine

variable [X : Ext]

/-- **Key generation.** On one holder, layout and plan, the premises on shapes and on the holder's state hold together after each round,
and so do those of finish. That take and finish return such runs is left out. -/
def Keygen.Met : Prop := ∀ aes, Real X aes → ∃ K k plan, Fits K ∧ Fit k ∧ Same K k ∧ Frazil.Serves k.terms K.profile ∧
  (∀ d ≤ 14, ∃ w r h, r.plan = plan ∧ r.done.val = d ∧ Before aes { K with work := w } k r (ofMove aes k (bytes r.rid.val)) h ∧
    Serves K.profile K.layout r) ∧
  ∃ w r h, r.plan = plan ∧ Holds (ofMove aes k (bytes r.rid.val)) K.profile 15 w h ∧ r.done.val = 15 ∧ Ends K.layout r

/-- **Batches.** In both forms, and whether the check folds or not, the premises on shapes and on the holder's state hold together, with nonces
and kits due. That take and finish return such runs is left out. -/
def Batch.Met : Prop := ∀ aes, Real X aes → ∀ form (folds : Bool), ∃ p j, ∃ (B : batch.Batch) (r : seed_engine.run.Run),
  p.form = form ∧ (Folds p ↔ folds) ∧ Listed p ∧ Admits p B.order ∧ Laid p B.order B.layout r.plan ∧ Took p B.order B.layout r ∧ Passed p B.order B.layout r ∧ Drawn p j B ∧ Formed p B ∧
  dueNonces B.layout r ≠ [] ∧ dueKits B.layout r ≠ []

end Refine.Frazil
