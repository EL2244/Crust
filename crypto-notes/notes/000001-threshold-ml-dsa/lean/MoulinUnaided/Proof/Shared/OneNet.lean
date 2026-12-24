import Moulin.Proof.Engine.EndCountCost
import Moulin.Proof.Majority.Keep.Digest
import Moulin.Proof.Majority.Link.ComCoin
import Moulin.Proof.Majority.Link.StringLaw
import MoulinUnaided.Layout.Placing
import MoulinUnaided.Proof.Whole.Kem.NetLawful
import MoulinUnaided.Whole.Digest.Handed
import MoulinUnaided.Whole.Pairwise.KemHosts
open Common.Coin MoulinUnaided.Layout MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.Pairwise
noncomputable section
namespace MoulinUnaided.Whole.Parts.Sizes
open Classical Function Shared.Games Common MoulinUnaided.Box Shared.Gauss.Tool
open Moulin.Engine
open MoulinUnaided.Whole.Pairwise.KemCode (Ans)
open MoulinUnaided.Whole.Pairwise.OnHosts (started)
open MoulinUnaided.Whole.Pairwise.OnHosts.KemCode (closed pinned)
open Moulin.Proof.Called.Net (reread lawful_idle fix typing)
variable {G : Box.Setup} {α : Type}
attribute [local irreducible] LatticeCommit.comKeys layoutOf placing

theorem net_idle {G : Moulin.Engine.Setup} {It Pad Share Long P σ σ₀ Q : Type} {R : Q → Type} {n : ℕ} [Fintype Pad] [Nonempty Pad]
    [Fintype Share] [Nonempty Share] [Fintype Long] [Nonempty Long] {B : Stack G It Pad Share Long σ₀ R}
    {A : P → Codes G It Pad Share Long} {Y} {Λ : Lines.Many n R α} {S : Sight (Handed.net B A Y Λ) σ} {Γ Γ'}
    {g : Pairwise.Ghost S} (h : Lawful Γ 0 g) (init : Γ'.init = Γ.init)
    (each : ∀ x, Γ'.answer x = Γ.answer x ∨ (∃ y, x = .free y) ∧ ∀ z, ∀ r ∈ (distM 0 (Γ'.answer x z)).support, r.2 = z) :
    Lawful Γ' 0 g := by
  have same (x) (n : ∀ y, x ≠ .free y) : Γ'.answer x = Γ.answer x := (each x).resolve_right fun ⟨⟨y, e⟩, _⟩ => n y e
  refine lawful_idle h init (fun x => (each x).imp_right And.right) ?_ ?_
  · rintro ⟨x, _ | y⟩ u z
    exacts [rfl, congrArg (fun h => Coin.Prog.bind (h z) _) (same (.book x) fun _ => nofun)]
  · rintro ⟨x, _ | y⟩ v u z
    exacts [congrArg (fun h => Coin.Prog.bind (h z) _) (same (.drop x) fun _ => nofun),
      congrArg (fun h => Coin.Prog.bind (h z) _) (same (.pass x y v) fun _ => nofun)]
end MoulinUnaided.Whole.Parts.Sizes
