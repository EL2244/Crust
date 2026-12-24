import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Proof.FlowBase
import MoulinMajority.Proof.Packed.UpAfter
noncomputable section
namespace MoulinMajority
variable {G : Setup} {d : Transcript G}

theorem Transcript.after_of_make {ρ : ℕ} (h : d.afterCommit.task = .keygen ρ) : d.afterCommit = d :=
  after_plain (Task.plain_of_make (Task.after_make.1 (d.after_t ▸ h)))
theorem Transcript.after_of_hand {S key ρ} (h : d.afterCommit.task = .reshare S key ρ) : d.afterCommit = d :=
  after_plain (Task.plain_of_hand (Task.after_hand.1 (d.after_t ▸ h)))
theorem Transcript.after_of_rid {I : SessionId G} {ρ : ℕ} (hI : d.sid = some I) (h : I.1 = .keygen ρ) : d.afterCommit = d := by
  obtain ⟨r, -, rfl⟩ := Option.map_eq_some_iff.1 hI
  exact after_plain (Task.plain_of_make h)
theorem make_of_matches {t : Task G} (h : t matches .keygen _) : ∃ ρ, t = .keygen ρ := by cases t <;> simp_all
end MoulinMajority
