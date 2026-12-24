import MoulinHelped.Counted.Proof.Programs.KeyUse
noncomputable section
set_option exponentiation.threshold 400
namespace MoulinHelped.Counted.Programs
open Shared.Games Moulin.Proof MoulinHelped MoulinHelped.Counted.Programs.Key
open MoulinMajority.Reduction (Ask)
variable {G : Setup} (k : Kit G)
theorem Key.capped (E : _root_.Cost.Library) {β π : ℕ} [L : Lends E G k β π] : Capped G.caps :=
  have := L.caps; ⟨by change 8 * G.maxBatches ≤ _; omega, by change G.maxAttempts ≤ _; omega⟩
end MoulinHelped.Counted.Programs
