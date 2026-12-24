import MoulinMajority.Counted.Proof.Programs.KeyUse
noncomputable section
set_option exponentiation.threshold 400
namespace MoulinMajority.Counted.Programs
open Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority MoulinMajority.Counted.Programs.Key
open MoulinMajority.Reduction (Ask)
variable {G : Setup} (k : Kit G)
theorem Key.capped (E : _root_.Cost.Library) {β π : ℕ} [L : Lends E G k β π] : Capped G.caps :=
  have := L.caps; ⟨by change 8 * G.maxBatches ≤ _; omega, by change G.maxAttempts ≤ _; omega⟩
end MoulinMajority.Counted.Programs
