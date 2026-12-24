import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Signer.Engine.LinkWitWalk
import Moulin.Proof.Signer.Whole.AlgRingRoot
import Moulin.Proof.Signer.Whole.Base
open Common
noncomputable section
namespace Moulin.Base.Four.Wit.Walk
open Classical Function
open Common (Tab lazyT Agrees Ext)
variable {Z β γ : Type} {V : Z → Type} {Ω : (z : Z) → V z}
theorem Walk.split {p : Prog Z V β} {f : β → Prog Z V γ} {b} (h : Walk Ω (p >>= f) b) :
    ∃ a, Walk Ω p a ∧ Walk Ω (f a) b := by
  induction p with
  | ret a => exact ⟨a, .ret a, h⟩
  | draw q g ih => cases h with | draw x hx h => exact (ih x h).imp fun _ h => ⟨.draw x hx h.1, h.2⟩
  | ask z g ih => cases h with | ask h => exact (ih _ h).imp fun _ h => ⟨.ask h.1, h.2⟩
end Moulin.Base.Four.Wit.Walk
