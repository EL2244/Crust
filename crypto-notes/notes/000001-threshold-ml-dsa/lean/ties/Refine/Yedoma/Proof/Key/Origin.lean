import Refine.Yedoma.Proof.Key.Pure
/-! # Origins, in the forms that this crate reads -/
noncomputable section
namespace Refine.Yedoma
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust yedoma Classical
open _root_.seed_engine (keys.Keys)
open Refine.SeedEngine (Matches)
open Refine.SeedEngine.Proof

theorem keys_origin (k : keys.Keys) : seed_engine.keys.Keys.impl.origin k = ok k.origin := rfl
theorem origin_decode (b : Slice U8) : seed_engine.keys.Origin.decode b ⦃ r => Matches Eq r (originOf (bytes b.val)) ⦄ := by
  refine spec_mono (Store.origin_decode_spec b) fun r hr => ?_
  cases r with
  | Ok o => rw [← show _ = bytes b.val from hr, originOf_bytes]; rfl
  | Err e => rw [originOf, dif_neg hr.2, hr.1]; rfl

end Refine.Yedoma
