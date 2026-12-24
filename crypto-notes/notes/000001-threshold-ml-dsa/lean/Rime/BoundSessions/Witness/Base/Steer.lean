import Rime.BoundSessions.Witness.Base.Key
import Rime.Witness.Live.SignFlip
open Rime.Encoding
namespace Rime.BoundSessions.Encoding
export Rime.Encoding (padded)
end Rime.BoundSessions.Encoding
namespace Rime.BoundSessions.Live
export Rime.Live (Sign.ballOf Sign.ev Sign.flip Sign.hash ev fine)
end Rime.BoundSessions.Live
noncomputable section
namespace Rime.BoundSessions.Model.Wit
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Live
open Rime.Live.Sign (chal byte msgOf)
variable {Z : Type} {V : Z → Type} (g : (z : Z) → V z) (H : Bytes → Prog Z V Out) (hf : ∀ y, Sign.ev g (H y) = Sign.hash y)
include hf
omit hf
theorem plain_fine : ¬ Whole.Headed (B.bytes fine) ∧ ¬ Whole.Headed (B.bytes (Sign.flip fine)) := by
  unfold Whole.Headed fine; decide +kernel
theorem plain_const (b : Fin 256) : ¬ Whole.Headed (B.bytes (fun _ => b : Out)) := by
  have : ∀ s ∈ Whole.tags, (padded s).getD 0 0 ≠ (padded s).getD 1 0 := by decide +kernel
  rintro ⟨s, hs, e⟩
  exact this s hs (by rw [← e]; rfl)
theorem plain_hash (y) : ¬ Whole.Headed (B.bytes (Sign.hash y)) := by
  unfold Sign.hash Sign.ballOf; split_ifs
  exacts [plain_fine.2, plain_fine.1, plain_const _, plain_const _, plain_const _]
theorem plain_zero : ¬ Whole.Half 0 := by unfold Whole.Half; decide +kernel
end Rime.BoundSessions.Model.Wit
