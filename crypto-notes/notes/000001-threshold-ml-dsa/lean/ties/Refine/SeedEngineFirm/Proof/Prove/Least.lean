import Refine.SeedEngine.Proof.Full.Runs.LeastCode
/-! # The block counts that least gives -/
namespace Refine.SeedEngine.Batch.Full.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result seed_engine Rust
open seed_engine.program hiding Ring Unit

theorem least_nats (W : Words64) (k l : Usize) (hk : 0 < k.val ∧ k.val < 2 ^ 32) : runs.least k l ⦃ r => nats r.val = least k.val l.val ⦄ := by
  have := depth_le_of hk.2 l.val
  rw [leastCode_eq W k l hk, spec_ok, Build.vec_val (by rw [List.length_map, least_length]; omega)]
  exact Counting.nats_words fun x hx => by have := least_small _ _ x hx; omega

end Refine.SeedEngine.Batch.Full.Code
