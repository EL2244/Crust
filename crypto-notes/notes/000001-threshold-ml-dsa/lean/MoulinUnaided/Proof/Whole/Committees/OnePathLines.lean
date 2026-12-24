import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Engine.TossTidyBase
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BaseRows
import MoulinUnaided.Proof.EngineWitness.CopyRound
import MoulinUnaided.Proof.Majority.Field
import MoulinUnaided.Proof.Signer.E.LinkWitWalk
import MoulinUnaided.Whole.Digest.Handed
import MoulinUnaided.Whole.Pairwise.Hosts
open Common MoulinUnaided.Whole.Pairwise.OnHosts
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Seeded.Follow
open Classical Finset MoulinUnaided.Engine.Witness.Walk
open Common (ofCoins)
open MoulinUnaided.Whole.DigestLayer.Lines (Many on wide widen apart)
variable {G : Moulin.Engine.Setup} {It Pad Share Long σ₀ σ₁ Q α α' : Type} {R : Q → Type} {n : ℕ} [Fintype Pad] [Nonempty Pad] [Fintype Share]
  [Nonempty Share] [Fintype Long] [Nonempty Long] {B : Stack G It Pad Share Long σ₀ R} {U : Lines.Reach B σ₁}

variable {N : Hosts G}
  {Λ : Many n R α} {Λ' : Many n R α'} (S : ∀ x, Lines.Reach B (Λ.σ x)) (S' : ∀ x, Lines.Reach (on B U) (Λ'.σ x))
  (O : (y : Empty ⊕ Λ.Z) → Two Nothing Λ.V y) (O' : (y : Empty ⊕ Λ'.Z) → Two Nothing Λ'.V y)
  (L : ∀ x, Λ.σ x → Λ'.σ x → Prop)
structure Pair : Prop where
  host : ∀ x q z z' r z₁, L x z z' → Walk O (Λ.host x q z) (r, z₁) → ∃ z₁', Walk O' (Λ'.host x q z') (r, z₁') ∧ L x z₁ z₁'
  reads : ∀ x z z', L x z z' → (S' x).sealed z' = (S x).sealed z ∧ (S' x).pads z' = (S x).pads z
  regate : ∀ x z z' T π, L x z z' → ((S' x).regate T π z').1 = ((S x).regate T π z).1 ∧ L x ((S x).regate T π z).2 ((S' x).regate T π z').2
  repad : ∀ x z z' g l j π, L x z z' → ((S' x).repad g l j π z').1 = ((S x).repad g l j π z).1 ∧
    L x ((S x).repad g l j π z).2 ((S' x).repad g l j π z').2
abbrev New (Λ' : Many n R α') := Public N × Handed.All G It Λ'
end MoulinUnaided.Whole.DigestLayer.Seeded.Follow
