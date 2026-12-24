import MoulinUnaided.Carries.Proof.Shared.RedrawPairGate
import MoulinUnaided.Carries.Proof.Shared.RedrawPairRun
import MoulinUnaided.Proof.Shared.RedrawPair
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared.Redraw
open Classical Finset Moulin.Engine.Redraw
open scoped ENNReal
variable {G : Setup} {F : Face G} {ρ : Rules G} {S : Moulin.Engine.Task G → Crs G} {π : Moulin.Engine.Task G → Trapdoor G} {i : ℕ} {u u' : Secrets}
  {H : Bytes → Out} {U : Upper F} {base : U.σ → Tossed G} {coins : U.σ → Tossed G → U.σ}
  {takes : Moulin.Engine.Task G → U.σ → Prop}
variable {x : Move F} {y y' : World G × U.σ} {b b' : Bool} (C : Ctx ρ H U base coins takes) (h : InvC ρ S π i u U base y)
  (h' : InvC ρ S π i u' U base y') (hs : Redraw.Sim ρ i u u' U base coins y y')
include C h h' hs
theorem pair_stepC (hx : ¬ Stop i U takes x y) :
    Joint (stepC ρ S π i u H U b x y) (stepC ρ S π i u' H U b' x y') fun r r' =>
      r.1 = r'.1 ∧ Redraw.Sim ρ i u u' U base coins r.2 r'.2 ∨ Lost ρ i u u' r.2.1 ∧ Lost ρ i u' u r'.2.1 := by
  by_cases g : ∃ c v, x = .pass c v
  · obtain ⟨c, v, rfl⟩ := g; exact pair_gateC C h h' hs hx
  · exact pair_otherC (calm_blurred C) h.1 hs fun c v e => g ⟨c, v, e⟩
end MoulinUnaided.Engine.Shared.Redraw
