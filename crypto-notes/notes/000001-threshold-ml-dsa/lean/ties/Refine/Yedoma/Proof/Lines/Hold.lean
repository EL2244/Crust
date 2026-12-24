import Refine.Yedoma.Proof.Lines.Rounding
import Refine.Yedoma.Proof.Lines.Nonce
/-! # The circuits on lines in the clear -/
namespace Refine.Yedoma.Proof
open _root_.ExactSeeds.Lines _root_.ExactSeeds.Proof

theorem linesHold : LinesHold := by
  intro σ W S G V C u n
  have U := C.units n
  refine ⟨fun _ h => (U.flag' h).lift (by omega), fun k words h => ⟨(U.nonce' h).lift (by omega), fun ht =>
    ((U.rounding' h ht).lift (by omega)).imp fun r u' _ (hr : _ ∧ _ ∧ _ ∧ V.Each u' n _) =>
    ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.mono fun l _ e => ⟨e.1, e.2.1, e.2.2.1, fun w hw => ?_⟩⟩, (U.keyBits' h).lift (by omega)⟩,
      fun k words h => ⟨fun _ a b => (U.digit' h a b).lift (by omega), fun _ a => (U.mask' h a).lift (by omega)⟩⟩
  split at hw
  · next c =>
    obtain ⟨r, hq, e1, e2⟩ := hw
    subst c
    have e : V.line (.leaders 1) n 23 words l = num 23 (V.row (words.getD 0 []) l) + (r + 8191) := by
      simp only [Reading.line, Code.row, Code.offset, Finset.sum_range_succ, Finset.sum_range_zero, Pi.add_apply, Pi.zero_apply, e1]
      omega
    rw [e] at e2 ⊢
    rw [mid, if_pos rfl]
    exact roundingOne _ r w (num_lt _ _) hq (by rw [← e2]; push_cast; ring)
  · next c => exact mid_fits h.1 e.2.2.2 c hw
end Refine.Yedoma.Proof
