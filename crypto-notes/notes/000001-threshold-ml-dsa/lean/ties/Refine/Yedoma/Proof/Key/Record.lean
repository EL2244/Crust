import Refine.Yedoma.Proof.Key.Origin
import Refine.SeedEngine.Proof.Keys
import Refine.SeedEngine.Proof.Setup.Start
/-! # Keys against the caller's record -/
noncomputable section
namespace Refine.Yedoma
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust yedoma Classical
open _root_.seed_engine (keys.Keys)
open Refine.SeedEngine (Words64 digest)
open Refine.SeedEngine.Proof

theorem decided {m : Result Bool} {P : Prop} (h : m ⦃ r => (r = true ↔ P) ⦄) : m = ok (decide P) :=
  (spec_imp_exists h).elim fun _ h => by rw [h.1, Bool.eq_iff_iff.2 (h.2.trans decide_eq_true_iff.symm)]

theorem lists_eq (W : Words64) (t) {kems} (h : FewKeys kems) : key.lists t kems = ok (decide (Serve t (owned kems.val))) := by
  refine decided ?_
  have lm : (owned kems.val).length = kems.val.length := by simp [owned]
  unfold key.lists
  dsimp only
  split
  · exact (spec_ok _).2 ⟨nofun, fun c => by have := c.1; scalar_tac⟩
  have ln : (owned kems.val).length = t.n.val := by scalar_tac
  step with Setup.holders_spec W kems h.1 h.2 as ⟨o, ho⟩
  split at ho
  · obtain ⟨a, rfl, e⟩ := Option.map_eq_some_iff.1 ho
    simp only [array_eq, spec_ok, decide_eq_true_eq]
    exact ⟨fun c => ⟨ln, ‹_›, c ▸ e⟩, fun c => Std.Array.ext _ _ (bytes_injective (e.trans c.2.2.symm))⟩
  · obtain rfl := Option.map_eq_none_iff.1 ho
    exact (spec_ok _).2 ⟨nofun, fun c => absurd c.2.1 ‹_›⟩

theorem origin_eq (b : Slice U8) :
    seed_engine.keys.Origin.of b = ok (.Dealt (keyName (bytes b.val))) := by
  obtain ⟨d, e, h⟩ := origin_of b
  rw [e, keyName, ← h, tagOf_eq (a := d) (List.take_of_length_le (by simp)).symm]

theorem named_eq (b : Slice U8) : key.named b = ok (keyName (bytes b.val)) := by simp [key.named, origin_eq]

theorem recorded_eq (W : Words64) (k : keys.Keys) (dealer) {kems} (h : FewKeys kems) :
    key.recorded k dealer kems = ok (decide (Recorded k (keyBytes dealer) (owned kems.val))) := by
  refine decided ?_
  unfold key.recorded Recorded
  cases dealer <;> simp only [keyBytes, origin_eq, keys_origin, Store.origin_eq, lists_eq W _ h, bind_tc_ok, spec_ok, Bool.and_eq_true,
    decide_eq_true_eq, Option.map_none, Option.map_some, Option.elim_none, Option.elim_some]

end Refine.Yedoma
