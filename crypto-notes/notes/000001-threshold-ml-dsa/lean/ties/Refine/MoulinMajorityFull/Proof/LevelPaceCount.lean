import Refine.MoulinMajorityFull.Proof.LevelPaceQ
open MoulinMajority MoulinMajority.ByteBlame
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Shared.Games Moulin.Proof Common
open Refine.MoulinMajorityFull.Coordinator
variable {G : Setup}

def isQuestion : ByteMove G ⊕ Option (ByteBlame.CoordRuns G × ByteBlame.View G) → Bool | .inr (some _) => true | _ => false
theorem questions_modelled (k : Kit G) (n : ℕ) : Law.Calls isQuestion (modelled k n) (32 * (n + 1) ^ 2) := by
  have e : (isQuestion : ByteMove G ⊕ Option (ByteBlame.CoordRuns G × ByteBlame.View G) → Bool) = Asks.question :=
    funext fun x => by rcases x with _ | _ | _ <;> rfl
  rw [e]; exact Asks.questions k n
end Refine.MoulinMajorityFull.Level
