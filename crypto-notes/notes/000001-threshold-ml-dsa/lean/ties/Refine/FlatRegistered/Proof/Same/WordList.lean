-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.Words
/-! # Bytes as a list of words -/
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Aeneas.Std.WP Refine.Aggregate aggregate_flat_verify_registered
open Aggregate.Reader (wordsOf)

theorem statement_words_spec (b : Slice U8) (h8 : 8 ∣ b.length) :
    statement.words b ⦃ r => wds r.val = wordsOf (bytes b.val) ⦄ := by
  have := b.property
  unfold statement.words
  exact spec_mono (put_words_spec _ b h8 (by simp; omega)) fun r hr => by simpa [wds] using hr

end Refine.FlatRegistered.Code
