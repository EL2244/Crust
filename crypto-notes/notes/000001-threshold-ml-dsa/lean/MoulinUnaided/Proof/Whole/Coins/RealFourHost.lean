import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Engine.TossTidyBase
import Moulin.Proof.Gauss.Core.OneJoinBase
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BaseRows
import MoulinUnaided.Whole.Pairwise.Prf
noncomputable section
open Classical Shared.Games Common MoulinUnaided.Box
open Common (Game Nothing)
open Common.Hop (Weigh)
namespace MoulinUnaided.Whole.Draws
variable {Z β σ : Type} {V : Z → Type}
theorem one_call (z : Z) (g : V z → β) (s : σ) :
    (.ask (.inr z) fun o => .ret (g o, s) : Prog (Empty ⊕ Z) (Two Nothing V) (β × σ)) =
      (·, s) <$> (.ask (.inr z) fun o => .ret (g o) : Prog (Empty ⊕ Z) (Two Nothing V) β) := rfl
theorem one_weigh (z : Z) (g : V z → β) (k : ℕ) :
    Weigh (fun _ : Empty => false) k (.ask (.inr z) fun o => .ret (g o) : Prog (Empty ⊕ Z) (Two Nothing V) β) 1 :=
  ⟨le_rfl, fun _ => trivial⟩
theorem no_call (b : β) (s : σ) : (.ret (b, s) : Prog (Empty ⊕ Z) (Two Nothing V) (β × σ)) = (·, s) <$> .ret b := rfl
theorem no_weigh (b : β) (k : ℕ) : Weigh (fun _ : Empty => false) k (.ret b : Prog (Empty ⊕ Z) (Two Nothing V) β) 1 := trivial
end MoulinUnaided.Whole.Draws
