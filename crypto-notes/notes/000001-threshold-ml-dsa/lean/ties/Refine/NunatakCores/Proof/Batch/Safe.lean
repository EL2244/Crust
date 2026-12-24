import Refine.NunatakCores.Proof.Batch.Safe.Reach
import Refine.NunatakCores.Proof.Batch.Steps
/-! # No reply makes a batch halt -/
noncomputable section
namespace Refine.NunatakCores.Prep.Sound
open Aeneas Aeneas.Std Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine (Abort keys.Keys)
open seed_engine.program (Plan Wire Public Family)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Layout Slot Fresh Piece Origin)
open Common (Bytes)
open Refine.NunatakCores.Proof Refine.SeedEngine.Batch.Proof.Safe

theorem flow_of {p o A l P} (h : Lays p o A l P) : Flow l P :=
  ⟨h.flow.1, fun L m w mw => free_of (h.flow.2.1 L m w mw), fun w hw => ⟨(h.flow.2.2 w hw).1, (h.flow.2.2 w hw).2.1⟩,
    fun w hw => (h.flow.2.2 w hw).2.2.1, fun w hw a ha => free_of ((h.flow.2.2 w hw).2.2.2 a ha)⟩
theorem _root_.Refine.NunatakCores.Prep.safe_holds [X : nunatak_cores.Ext] : Safe := safe_of starts_holds steps_holds fun W p terms A o l P ho e => by
  obtain ⟨r, e', h⟩ := laid W p terms A o ho
  obtain ⟨-, L, R, F, -⟩ := h l P (by simpa [e] using e'.symm)
  exact ⟨L, flow_of L, R, F⟩
theorem masks_blind {sh : key.Share} (z : sh.group.profile.sealed) (rid fresh fresh') :
    batch.own_masks sh rid fresh = batch.own_masks sh rid fresh' := by
  have seed (k) : batch.seed sh rid fresh k = batch.seed sh rid fresh' k := by simp only [batch.seed, z, if_true]
  funext count rank
  unfold batch.own_masks batch.masks batch.masks_loop0 batch.masks_loop0.body
  simp only [seed]
theorem _root_.Refine.NunatakCores.Prep.unseeded_holds [nunatak_cores.Ext] : Unseeded := by
  refine ⟨fun P fresh fresh' b z => ?_, fun sh k salt request o held fresh fresh' l z => ?_⟩
  · unfold party.Party.join batch.Batch.start batch.Batch.begin
    simp only [lift, bind_tc_ok, masks_blind z _ fresh.to_slice fresh'.to_slice]
  · cases l <;> simp only [start, coarseMasks, maskSeed, z, if_true]

end Refine.NunatakCores.Prep.Sound
