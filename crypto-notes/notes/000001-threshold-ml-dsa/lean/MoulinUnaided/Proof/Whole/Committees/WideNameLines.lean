import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Engine.TossTidyBase
import Moulin.Proof.Gauss.Core.OneJoinBase
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BasePlus
import MoulinUnaided.Whole.Pairwise.Prf
open Common
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Lines.Ends.Rows
open Classical MoulinUnaided.Whole.Pairwise
open Common (ofCoins Leaves)
open Common.Hop (leaves_bind leaves_true)
variable {It Pad Share Long σ₀ Q α β : Type} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long]

theorem leaves_unmap {γ Q' : Type} {R' : Q' → Type} {f : β → γ} {P : γ → Prop} {p : Prog Q' R' β} (h : Leaves P (f <$> p)) :
    Leaves (fun b => P (f b)) p := by
  induction p with
  | ret b => exact h
  | draw q g ih => exact fun b => ih b (h b)
  | ask y g ih => exact fun b => ih b (h b)
end MoulinUnaided.Whole.DigestLayer.Lines.Ends.Rows
