import Refine.Nunatak.Witness.Joined
import Nunatak.Whole.Proof.Bytes
/-!
# The premises of SecureRead hold with raw bytes of KMAC

At the names of batches F gives the bytes of KMAC that a batch reads, and the reading of these bytes gives the design's record
wherever no sampler runs past them.
-/
noncomputable section
namespace Refine.Nunatak.Keygen.Witness
open Classical Common Rust _root_.Nunatak _root_.Nunatak.Protocol
open _root_.Nunatak.Engine (B32)
open _root_.Nunatak.Engine.Labels (seedOf streamsOf Within wireDesign kmac)
open _root_.Nunatak.Whole (Raw rawOf)
open Refine.Nunatak.Engine.Exchange (padLen)

/-- The design's reading of a batch's record off its bytes. -/
def reading (e : B32 ≃ GF) (v : Raw padLen) : Nunatak.Engine.Wire.Record gfField etaMac padLen :=
  (seedOf (F := gfField) (M := etaMac) e e (streamsOf v.1), v.2)
/-- **The premises of SecureRead hold together** at the design's hashes, with the bytes of KMAC as the raw values. -/
def TogetherRead : Prop := AmpleKeygen → ∀ (X : nunatak.Ext) pk en de, @KemRuns X pk en de →
  (∀ seed m : Bytes, seed.length = 64 → m.length = 32 → en (pk seed) m ≠ none) →
  (∀ ek m m' : Bytes, m.length = 32 → m'.length = 32 → en ek m = none → en ek m' = none) →
  ∃ B kg, IsDesign B pk en de ∧ Nonempty (Game.Outside B) ∧ Game.Takes B ∧ Game.Coded ∧
    Game.Expands B (Nunatak.Whole.Bytes.joint padLen kmac kg) ∧ ∀ (e : B32 ≃ GF) k s, Within (F := gfField) e (streamsOf (rawOf padLen kmac k s).1) →
      (Nunatak.Engine.Keygen.Wire.readBy (reading e) (Nunatak.Whole.Bytes.joint padLen kmac kg) k (.inl s)).1.1 =
        wireDesign (F := gfField) (M := etaMac) e e padLen kmac k s
theorem togetherRead : TogetherRead := fun A X pk en de h a b => by
  obtain ⟨B, d, o, t, x, z⟩ := together A X pk en de h a b
  refine ⟨B, Joined.Witness.records B, d, o, t, z, Joined.Witness.expands _ x.2, fun e k s w => ?_⟩
  have y := (Nunatak.Whole.exact gfField etaMac e e padLen).2 kmac k s
  exact Prod.ext (y.1 w) y.2

end Refine.Nunatak.Keygen.Witness
