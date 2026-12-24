import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Engine.Inner
import MoulinUnaided.Proof.Whole.Channels.KeyCount
import MoulinUnaided.Whole.Commit.IdealToss
open MoulinUnaided.Whole.Pairwise
noncomputable section
namespace Moulin.Engine
open Classical
open _root_.Common (ofCoins)
open _root_.Common (Game Nothing)
variable {G : Setup} {F : Face G} {α β σ ι Q Q' : Type} {R : Q → Type} {n : ℕ}

def Move.heavy : Move F → Bool | .base _ | .look => false | _ => true
set_option exponentiation.threshold 512 in
def Act.heavy : Act F → Bool | .move y => y.heavy | .oracle _ => false

namespace Keys
variable {w v : Q → ℕ}
theorem _root_.MoulinUnaided.Whole.Pairwise.Wt.less {p : Common.Coin.Prog Q R β} (h : Wt w p n) (l : ∀ x, v x ≤ w x) : Wt v p n := by
  induction p generalizing n with
  | ret => trivial
  | coin j k ih => exact fun i => ih i (h i)
  | ask x k ih => exact ⟨(l x).trans h.1, fun r => (ih r (h.2 r)).mono (Nat.sub_le_sub_left (l x) _)⟩
end Keys
end Moulin.Engine
