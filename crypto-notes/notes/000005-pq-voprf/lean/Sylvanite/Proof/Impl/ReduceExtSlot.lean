import Sylvanite.Proof.Impl.WireBytes
import Sylvanite.Gen.Reduce.Extract
/-! The key under which the index keeps a call. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce

namespace Sylvanite.Impl
open Hash

theorem slot_spec (tg : U64) (dg : Slice U64) (h : dg.length ≤ num(digestWords)) :
    extract.slot tg dg ⦃ k => bytesV k.val = hashIn tg.bv (wordsV dg.val) ⦄ := by
  unfold extract.slot
  have := usize_max_ge
  step as ⟨s, hs⟩
  step with words_to_bytes_spec' s (alloc.vec.Vec.new U8) (by simp [hs]; omega) as ⟨k, hk⟩
  have lk : k.val.length = 8 := by
    have := congrArg List.length hk
    simpa [hs, bytes, wordsV, Fips202.length_bytesOfLane] using this
  refine WP.spec_mono (words_to_bytes_spec' dg k (by scalar_tac)) fun o ho => ?_
  rw [ho, hk, hs]
  simp [hashIn, bytes, wordsV, bytesV]

end Sylvanite.Impl
