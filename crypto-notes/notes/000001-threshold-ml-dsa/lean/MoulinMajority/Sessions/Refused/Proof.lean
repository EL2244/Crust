import MoulinMajority.Sessions.Refused.Statement
import MoulinMajority.Sessions.Main
import Common.Threshold.Refused.Proof.Swapped
/-! # The sessions do not read the old committee of a command to reshare -/
noncomputable section
namespace MoulinMajority.Sessions.Refused.Proof
open Common Common.Threshold Common.Threshold.Refused
theorem deaf (G : Setup) (V Y : Type) (D : Form G V Y) : (model D).Deaf := static_deaf fun i n x => by
  rcases x with (_ | ⟨h, c, a⟩ | _ | _ | _) | _
  case inl.reshare =>
    funext z s
    have : ∀ k m, step D.level i s.1.1 z m k (.inl (.reshare ⟨h.key, 1, ∅, h.com.label⟩ c a)) =
        step D.level i s.1.1 z m k (.inl (.reshare h c a)) := by
      intro k m; unfold step; cases k <;> cases m.batch <;> rfl
    simp only [voided, this]
  all_goals rfl
theorem unforgeable : Unforgeable := fun G V Y D => ⟨deaf G V Y D, fun n₀ M₀ S₀ n M level A f o m =>
  (swap_exact _ _ _ _ _ _ (deaf G V Y D) ..).trans_le
    (Sessions.unforgeable G V Y D n₀ M₀ S₀ n M level _ f (swap_oracles o) (swap_sends m))⟩
end MoulinMajority.Sessions.Refused.Proof
