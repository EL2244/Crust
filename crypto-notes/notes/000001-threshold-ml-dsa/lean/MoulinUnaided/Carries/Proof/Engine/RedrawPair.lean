import Moulin.Proof.Engine.RedrawPair
import MoulinUnaided.Carries.Proof.Engine.RedrawPairGate
import MoulinUnaided.Carries.Proof.Engine.RedrawPairRest
import MoulinUnaided.Carries.Proof.Engine.RedrawPairRun
open Common
noncomputable section
namespace Moulin.Engine.Redraw
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {ρ : Rules G} {s : Crs G} {π : Trapdoor G} {i : ℕ} {u u' : Secrets}
  {H : Bytes → Out} {U : Upper F} {base : U.σ → Tossed G} {coins : U.σ → Tossed G → U.σ}
  {takes : Task G → U.σ → Prop}
variable {x : Move F} {y y' : World G × U.σ} {b b' : Bool} (C : Ctx ρ H U base coins takes) (h : InvC ρ s π i u U base y)
  (h' : InvC ρ s π i u' U base y') (hs : Sim ρ i u u' U base coins y y')
include C h h' hs
theorem pair_stepC (hx : ¬ Stop i U takes x y) :
    Joint (stepC ρ s π i u H U b x y) (stepC ρ s π i u' H U b' x y') fun r r' =>
      r.1 = r'.1 ∧ Sim ρ i u u' U base coins r.2 r'.2 ∨ Lost ρ i u u' r.2.1 ∧ Lost ρ i u' u r'.2.1 := by
  cases x with
  | base x => exact pair_baseC C hs x
  | start j t => exact pair_startC C hs j t
  | audit c => exact pair_auditC hs c
  | coin e d => exact pair_coinC C hs e d
  | pass c v => exact pair_gateC C h h' hs hx
  | reply c r held off => exact pair_replyC C h hs c r held off
  | look => exact pair_lookC hs
end Moulin.Engine.Redraw
