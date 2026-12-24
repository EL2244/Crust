import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Signer.Whole.AlgRingRoot
import Moulin.Proof.Signer.Whole.Base
import MoulinHelped.Proof.Packed.SizeForms
open MoulinMajority
noncomputable section
namespace MoulinHelped.ByteBlame.Road
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {c : Party G → ℕ}

theorem fit_agrees {s : Finset (Party G)} {f : ℕ} {x y : Party G → Vals} (h : ∀ j ∈ s, x j = y j) : fit G.point s f x = fit G.point s f y :=
  congrArg (fun P : (ℕ → Vals) → Prop => if h : ∃ c, P c then some h.choose else none)
    (funext fun _ => propext (forall₂_congr fun j hj => by rw [h j hj]))
def gotBy (t : Task G) (s : Outgoing G OutputShares) (b : Party G → Message G) (j i : Party G) : Vals :=
  if s.spread then codeword t.f (b i).toCoordinator (G.point j) else if i ∈ t.parties then (b i).entry i else 0
end MoulinHelped.ByteBlame.Road
