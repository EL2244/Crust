import Refine.NunatakCores.Statement.BatchParts
import Refine.NunatakCores.Proof.Batch.Deal
/-! # The calls that another signer makes -/
noncomputable section
namespace Refine.NunatakCores.Prep
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open nunatak_cores.profile (Profile Form Roles)
open nunatak_cores.layout (Origin)
open Refine.NunatakCores.Proof
open seed_engine (Abort keys.Keys)
open seed_engine.program (Plan)
open nunatak_cores.layout (Layout Slot Fresh Piece)

theorem deals_holds : Deals := fun W _ _ F h R =>
  ⟨fun _ a b c d e g => spec_mono (deal_spec ⟨W, h, R⟩ F g a ⟨b, c⟩ d e) fun _ m => m.1.runs,
    fun p v _ _ _ _ a b c d e f g i j k => spec_mono (summed_spec ⟨W, h, R⟩ p F v a ⟨b, c⟩ ⟨d, e⟩ f ⟨g, i, j⟩ k) fun _ m => m.1⟩
theorem places_holds : Places := by
  refine ⟨fun _ _ copy hc o side n new old parts a b c d e f g h i j => place_spec copy hc o side n new old parts a b c d ⟨e, f⟩ ⟨g, h⟩ i j,
    fun m w signers count k y a b c d e => ?_⟩
  obtain ⟨h, l⟩ := holdsBits_of (v := .k y) a
  exact void_spec w signers count k h (b.imp (fun e => by subst e; rfl) l.trans) c d e

end Refine.NunatakCores.Prep
