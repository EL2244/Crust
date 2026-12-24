import Refine.GlazeSamples.Proof.Tags.Base
/-! # The premises on tags and keys can be met -/
noncomputable section
namespace Refine.GlazeSamples.Tags
open Aeneas Aeneas.Std Rust glaze_lasting_samples
open MoulinUnaided.Ring (big big_one)
open moulin_mpc.ring.int192 (I192)
set_option exponentiation.threshold 400

/-- **At both moduli** some place with a value, a digit, a noise and a rest that are not zero meets the premises of Rounds, at a counter that is not zero,
and the counter 0 does not clear it. Lists of ones meet the readings of one place. -/
theorem met : (∀ k, k = onP ∨ k = onQ → ∃ (os w er s rs lt dt d lk : ℤ) (t : ℕ), centre k s + rs ≡ os + k.cell * w + er [ZMOD Q2] ∧ lk ≡ d * os - lt [ZMOD Q2] ∧
      |d| ≤ 1024 ∧ |d * er - dt| ≤ 47 * 10 ^ 9 ∧ Clear k (lt + dt) rs t ∧ ¬ Clear k (lt + dt) rs 0 ∧ w ≠ 0 ∧ d ≠ 0 ∧ er ≠ 0 ∧ rs ≠ 0) ∧
    ∃ (a b : List I192) (g : List I32), Bigs a (20 * 1) 1 ∧ Bigs b 1 1 ∧ Smalls g 1 2048 := by
  refine ⟨fun k h => ⟨centre k 1 - k.cell, 1, 1, 1, 1, 0, 1, 1, centre k 1 - k.cell, 1, by ring_nf; rfl, by ring_nf; rfl, by norm_num, by norm_num, ?_, ?_, by norm_num⟩,
    .replicate 20 I192.ONE, .replicate 1 I192.ONE, .replicate 20 1#i32, ⟨rfl, fun _ _ => by simp [-List.reduceReplicate, big_one]⟩,
    ⟨rfl, fun _ _ => by simp [-List.reduceReplicate, big_one]⟩, ⟨rfl, fun _ _ => by simp [-List.reduceReplicate]⟩, fun _ _ => by simp⟩ <;>
  rcases h with rfl | rfl <;> simp only [Clear, margin, shifted, shift, Kind.cell, q2_val, GlazeLasting.Q, Moulin.P] <;> norm_num

end Refine.GlazeSamples.Tags
