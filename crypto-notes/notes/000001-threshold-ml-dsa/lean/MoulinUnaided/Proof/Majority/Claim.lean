import Moulin.Engine.Reductions
import MoulinUnaided.Proof.Majority.Field
noncomputable section
namespace Moulin.Engine.Maj
open Classical Finset
open _root_.Common (ofCoins)
open _root_.Common (Layer Game Nothing)
open Common.Hop (lower)
variable {G : Setup} {F : Face G} {α β : Type}

def Opens : Rounds G (Option β) → ℕ → Prop
  | .done b, n => b.isSome → n = 0
  | .step toss say _ k, n => (toss ↔ n = 2) ∧ (say ↔ n = 1) ∧ ∀ h, Opens (k h) (n - 1)

variable (K : After F α)
def Unread : Prop := ∀ v s (e e' : Outputs G), e.t = e'.t → e.t.to = none → e.told = e'.told →
  (∀ j ∈ e.t.old \ G.C, e.shares j = e'.shares j) → K.enter v e s = K.enter v e' s
end Moulin.Engine.Maj
