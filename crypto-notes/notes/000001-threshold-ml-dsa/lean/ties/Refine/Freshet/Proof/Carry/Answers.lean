import Refine.Freshet.Statement.Prepare.Answers
/-! # The moves that the game answers -/
noncomputable section
namespace Refine.Freshet.Whole
open Common Spec Prepare Classical _root_.Freshet

theorem body_inj (m : Members) (i : ℕ) {x y : Bytes} (e : Nilas.formatted [] (m.message i x) = Nilas.formatted [] (m.message i y)) : x = y := by
  unfold Nilas.formatted Members.message at e
  exact List.append_cancel_left (List.append_cancel_left e)
theorem answers : Answers := by
  intro _ Y T a k s
  refine ⟨fun z h1 h2 => ⟨?_, rfl, Bool.false_ne_true⟩, fun i hi body hb => ⟨?_, rfl⟩⟩
  · have : Callable z := by
      cases z <;> first | trivial | exact absurd rfl (h1 _ _) | exact h2 _ _ _ rfl
    rw [host, if_pos this]
  · rw [host]
    refine if_pos ⟨hi, fun ⟨b, e, h⟩ => ?_⟩
    obtain rfl := body_inj _ _ e
    rcases h with h | ⟨h, κ, v, c⟩ | ⟨h, -⟩
    exacts [(hb _ h).1 rfl, (hb _ h).2.2 rfl κ v c, (hb _ h).2.1 rfl]

end Refine.Freshet.Whole
