import Ml87.Glaze.MoulinUnaided.Proof.Shared.RedrawPairGate
import Ml87.Glaze.MoulinUnaided.Proof.Shared.RedrawPairRun
-- A copy of `MoulinUnaided.Proof.Shared.RedrawPair`, cut to what is used here, with no constant changed.
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Shared.Redraw
open Classical Finset Moulin.Engine.Redraw
open scoped ENNReal
variable {G : Setup} {F : Face G} {ρ : Rules G} {S : Moulin.Engine.Task G → Crs G} {π : Moulin.Engine.Task G → Trapdoor G} {i : ℕ} {u u' : Secrets}
  {H : Bytes → Out} {U : Upper F} {base : U.σ → Tossed G} {coins : U.σ → Tossed G → U.σ}
  {takes : Moulin.Engine.Task G → U.σ → Prop}
variable {x : Move F} {y y' : World G × U.σ} {b b' : Bool} (C : Ctx ρ H U base coins takes) (h : Inv ρ S π i u U base y)
  (h' : Inv ρ S π i u' U base y') (hs : Redraw.Sim ρ i u u' U base coins y y')
include C h h' hs
theorem pair_step (hx : ¬ Stop i U takes x y) :
    Joint (step ρ S π i u H U b x y) (step ρ S π i u' H U b' x y') fun r r' =>
      r.1 = r'.1 ∧ Redraw.Sim ρ i u u' U base coins r.2 r'.2 ∨ Lost ρ i u u' r.2.1 ∧ Lost ρ i u' u r'.2.1 := by
  by_cases g : ∃ c v, x = .pass c v
  · obtain ⟨c, v, rfl⟩ := g; exact pair_gate C h h' hs hx
  · exact pair_other (calm_blurred C) h.1 hs fun c v e => g ⟨c, v, e⟩
end MoulinUnaided.Engine.Shared.Redraw
