import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Majority.End.AimFlow
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BaseRows
import MoulinUnaided.Proof.Shared.KeyPlan
import MoulinUnaided.Proof.Whole.Crs.Plan
import MoulinUnaided.Proof.Whole.Flat.KeySplit
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer
open Classical Finset
open MoulinUnaided.Whole.LatticeCommit (Reply)
open MoulinUnaided.Whole.Lines.Key (pattern)
variable {G : Setup} {F : Face G} {β : Type}

def led : (x : Act (upper F)) → Reply x → Option (Finset (Fin 256)) → Option (Finset (Fin 256))
  | .move (.start j ⟨.make n⟩), (some _, _), o => if (honest (G.on n)).head? = some j then some (pattern G n) else o
  | _, _, o => o
def Even : Prog (Act (upper F)) Reply β → Option (Finset (Fin 256)) → Prop
  | .ret _, _ => True
  | .draw q k, o => ∀ b ∈ q.support, Even (k b) o
  | .ask x k, o => (∀ j n, x = .move (.start j ⟨.make n⟩) → (honest (G.on n)).head? = some j → ∀ s ∈ o, s = pattern G n) ∧
      ∀ r, Even (k r) (led x r o)
def RareEven : Prop := Each fun G _ _ D name gate K ρ A v M => (∀ i, Even (A i) none) →
  ∀ (bad : ℕ → Points G → Set Coin) (δ : ℝ), 0 ≤ δ → (∀ r y, (unif Coin).toOuterMeasure (bad r y) ≤ .ofReal δ) →
  hitting D name gate K ρ bad A ≤ four D name gate K ρ bad A δ v M
end MoulinUnaided.Whole.CrsLayer
namespace MoulinUnaided.Whole.Lines.Key
open MoulinUnaided.Box MoulinUnaided.Join
def Evened : Prop := ∀ (G : Box.Setup) (α : Type) l nb (last : α → State G → Moulin.Proof.Box.X Bool) idle x i B, Idle x idle →
  CrsLayer.Even ((apart l nb last idle x i).run B ()) none
end MoulinUnaided.Whole.Lines.Key
