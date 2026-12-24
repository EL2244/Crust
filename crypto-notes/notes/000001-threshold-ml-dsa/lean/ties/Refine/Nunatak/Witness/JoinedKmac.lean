import Refine.Nunatak.Statement.JoinedKmac
import Refine.Nunatak.Witness.Joined
/-! # The premise of the bounds at KMAC is met at the design's hashes -/
noncomputable section
namespace Refine.Nunatak.Joined.Witness
open Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Function
open _root_.Nunatak.Engine (B32)
open _root_.Nunatak.Engine.Labels (kmac)
open _root_.Nunatak.Whole (rawOf)
open Refine.Nunatak.Engine
open Refine.Nunatak.Engine.Exchange (padLen)

/-- **AtKmac holds at the design's hashes and the crate's bodies for signing**, under the premises of MetAtKmac. The hedge, the
streams of a party's own seed and the oracles stay stand-ins. -/
def KmacMet : Prop := AmpleEngine → Keygen.AmpleKeygen → (Injective fun k => (rawOf padLen kmac k 0).1) →
  ∀ (X : nunatak.Ext) pk en de, @Keygen.KemRuns X pk en de →
  (∀ seed m : Bytes, seed.length = 64 → m.length = 32 → en (pk seed) m ≠ none) →
  (∀ ek m m' : Bytes, m.length = 32 → m'.length = 32 → en ek m = none → en ek m' = none) →
  ∃ (B : Keygen.Hashes) (_ : Keygen.Game.Outside B) (D : Whole.Outside) (e : B32 ≃ GF),
    Keygen.IsDesign B pk en de ∧ D.sign = made X ∧ D.O = realOracles ∧ AtKmac B D e e
theorem kmacMet : KmacMet := fun A A' one X pk en de h a b =>
  let ⟨B, C, D, e, _, d, s, o, R⟩ := metAtKmac A A' one X pk en de h a b
  ⟨B, C, D, e, d, s, o, d.str, R.2.2.1, R.1, R.2.1.2, one⟩

end Refine.Nunatak.Joined.Witness
