import NilasRoot.Proof.X509
/-! # A string that no approver forms counts as accepted -/
namespace NilasRoot.X509
open Common

/-- Under the empty context, a string that the reader refuses is read as the view `none`, which the verifier takes. A string that
begins with the byte 255 is not read at all. -/
def Other : Prop := ∀ P I n Z₀ root holds anchors serial, let Y := join P I n Z₀ root holds anchors serial
  (∀ M, read M = none → Y.read (formatted [] M) = some none) ∧ (∀ s g, Y.verify none s g = pure True) ∧
  ∀ m, Y.read (255 :: m) = none
theorem other : Other := by
  refine fun P I n Z₀ root holds anchors serial => ⟨fun M h => ?_, fun _ _ => rfl, fun m => if_pos (.inr rfl)⟩
  refine (if_neg ?_).trans (congrArg some ?_)
  · rintro (⟨c, M', l, a, -, e⟩ | e)
    exacts [a (same_context l (by decide) e.symm), by simp [formatted] at e]
  · split_ifs
    · exact (dif_neg fun ⟨_, e⟩ => absurd (same_context (by decide) (by decide) e) (by decide)).trans
        ((readMessage_formatted M).trans h)
    · rfl
end NilasRoot.X509
