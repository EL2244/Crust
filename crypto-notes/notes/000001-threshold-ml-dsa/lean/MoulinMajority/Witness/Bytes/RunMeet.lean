import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Gauss.Core.OneJoinBase
import MoulinMajority.Model.Bytes.Combined
import MoulinMajority.Proof.Packed.Base
import MoulinMajority.Witness.Bytes.RunStep
import MoulinMajority.Witness.OnBytes.Spec
open MoulinMajority.Approvals
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Shared.Games Common MoulinMajority
variable {G : Setup} (k : Kit G)

theorem wp_first_game {L : ℕ} : (game k L).first () = (ByteMove.Wit.Γ k).first () := rfl

theorem wp_goes {L : ℕ} {g : (z : (whole k L).Z) → (whole k L).V z} {γ : Type} {P : Prog (Call G) Reply γ}
    {x : Call G} {f : Reply x → Prog (Call G) Reply γ} (e : P = .ask x f) {s s' σ : (whole k L).σ}
    {r : Reply x} {a : γ} (st : Step (whole k L) g x s r s') (h : Goes (whole k L) g s' (f r) a σ) :
    Goes (whole k L) g s P a σ := by
  rw [e]; exact goes_ask st h
end MoulinMajority.OnBytes.Witness
