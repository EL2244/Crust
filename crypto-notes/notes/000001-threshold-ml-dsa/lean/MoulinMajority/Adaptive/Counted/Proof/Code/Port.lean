-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.Port`.
import MoulinMajority.Adaptive.Counted.Proof.Code.Rep
open Cost MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Moulin.Proof.Box (Ora Output)
variable {G : Setup} {α γ Q : Type} {R : Q → Type} (β : ℕ)

variable (φ : Fees)

def draft : _root_.Cost.Rep (Task G) := fun t w => sized (β + 2 ^ 17) t w ∧ (t.Ok → task t w)
def afterCall : _root_.Cost.Rep (OnlineMove G) := fun x w => match x with
  | .ora z => oraCall β z w | .look => w = tuple [num 5]
  | .next c r p => ∃ a b d, w = tuple [num 6, a, b, d] ∧ cnt c a ∧ common β r b ∧ priv p d
  | .sign c ts m => ∃ a b d, w = tuple [num 7, a, b, d] ∧ cnt c a ∧ fits (16 * β) (many (sized 9) β) ts b ∧ sized β m d
def moveCall : _root_.Cost.Rep (Move G) := fun x w => match x with
  | .start j t => ∃ a, w = tuple [num 1, code j, a] ∧ draft β t a
  | .reply c r p => ∃ a b d, w = tuple [num 2, a, b, d] ∧ cnt c a ∧ common β r b ∧ privE p d
  | .abort c => w.fst = num 3 ∧ cnt c w.snd | .look => w = tuple [num 4] | .online y => afterCall β y w
end MoulinMajority.Adaptive.Code
