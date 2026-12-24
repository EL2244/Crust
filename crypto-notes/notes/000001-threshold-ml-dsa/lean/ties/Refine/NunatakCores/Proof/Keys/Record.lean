import Refine.NunatakCores.Proof.Keys.Base
import Refine.SeedEngine.Proof.Setup.Start
/-! # Keys against the caller's record -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Proof Classical

theorem decided {m : Result Bool} {P : Prop} (h : m ⦃ r => (r = true ↔ P) ⦄) : m = ok (decide P) :=
  (spec_imp_exists h).elim fun _ h => by rw [h.1, Bool.eq_iff_iff.2 (h.2.trans decide_eq_true_iff.symm)]

theorem lists_eq (W : Words64) (t) {kems} (h : FewKeys kems) : key.lists t kems = ok (decide (Lists t kems)) := by
  refine decided ?_
  have same : (∀ x ∈ owned kems.val, x.length = 1568) ↔ ∀ x ∈ kems.val, x.val.length = 1568 := by simp [owned]
  unfold key.lists
  dsimp only
  split
  · exact (spec_ok _).2 ⟨nofun, fun c => by have := c.1; scalar_tac⟩
  have ln : kems.val.length = t.n.val := by scalar_tac
  step with Setup.holders_spec W kems h.1 h.2 as ⟨o, ho⟩
  split at ho
  · obtain ⟨a, rfl, e⟩ := Option.map_eq_some_iff.1 ho
    simp only [array_eq, spec_ok, decide_eq_true_eq]
    exact ⟨fun c => ⟨ln, same.1 ‹_›, c ▸ e⟩, fun c => Std.Array.ext _ _ (bytes_injective (e.trans c.2.2.symm))⟩
  · obtain rfl := Option.map_eq_none_iff.1 ho
    exact (spec_ok _).2 ⟨nofun, fun c => absurd (same.2 c.2.1) ‹_›⟩

theorem recorded_eq (W : Words64) (k dealer) {kems} (h : FewKeys kems) :
    key.recorded k dealer kems = ok (decide (OnRecord k dealer kems)) := by
  refine decided ?_
  unfold key.recorded OnRecord
  rcases dealer with _ | b
  · simp only [seed_engine.keys.Keys.impl.origin, Store.origin_eq, lists_eq W _ h, bind_tc_ok, spec_ok, Bool.and_eq_true, decide_eq_true_eq]
  obtain ⟨d, e, hd⟩ := origin_of b
  simp only [e, seed_engine.keys.Keys.impl.origin, Store.origin_eq, lists_eq W _ h, bind_tc_ok, spec_ok, Bool.and_eq_true, decide_eq_true_eq]
  refine and_congr_left' ⟨fun c => ⟨d, c, hd⟩, fun ⟨d', c, hd'⟩ => ?_⟩
  rw [c, Std.Array.ext _ _ (bytes_injective (hd'.trans hd.symm))]

theorem records_holds : Records := fun W _ h => ⟨fun t => by simp [lists_eq W t h], fun k d => by simp [recorded_eq W k d h]⟩

end Refine.NunatakCores.Proof
