import Moulin.Proof.Chain.LawAll
import MoulinUnaided.Proof.Shared.RowAll
import MoulinUnaided.Proof.Whole.Channels.LateRowAll
import MoulinUnaided.Proof.Whole.Flat.OneCore
open Moulin.Proof MoulinUnaided.Layout MoulinUnaided.Whole.CheckKeys MoulinUnaided.Whole.Lines MoulinUnaided.Whole.Parts
noncomputable section
namespace MoulinUnaided.Whole.Real
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine
open Common.Hop (tools)
open Moulin.Proof.Late (leak_calls verdict_calls leaked_calls)
open MoulinUnaided.Whole.Marking (onClaim)
attribute [local irreducible] LatticeCommit.comKeys layoutOf placing Layer.run
theorem silent : Silent := fun G l k idle x r => by
  refine ⟨fun A => (Chain.Wide.sis_same _ (same _ x r A)).symm.trans (Solvers.quiet ..),
    fun New A h => (Chain.Wide.sis_same _ (same _ x r A)).symm.trans ?_⟩
  let F (o : Claim) : Prop := o matches .found ..
  let e := verdict (G := G) New
  have a := Chain.leaves_run (registering l k e) (P' := F) h fun _ _ e => e
  have b := Chain.leaves_run (toKeys l k e) (P' := F) a fun _ _ e => e
  have y := Chain.leaves_run (toAsks l k e) (P' := F) b fun _ _ e => e
  have y : ∀ i, Leaves F ((ahead l k e).run A i) := ahead_run A ▸ y
  have z := Chain.leaves_run (toMat l k e) (P' := F) y fun _ _ e => e
  have u := Chain.leaves_run (toFlat l k e) (P' := F) z fun _ _ e => e
  refine silent_of r (Chain.leaves_run (apart l k.nb e (idle x) x onClaim) (P' := F) u fun o _ h => ?_)
  cases o
  · cases h
  · rfl
attribute [local irreducible] Game.chance soundnessError
variable (F : Fits) (S : Lines.Splits) (P : Lines.Passing)
include F S P
theorem bound_of : Bound := fun G l k idle ok hk hi _ h1 h2 =>
  ⟨against fun A v M b n => within ok hk b n F P (S G l k.nb idle ok hi).1 (relaxes.2 G).1 (verdict_calls _) fun x y z =>
      signing_eq x A v M _ _ ▸ unmet_le tools Parts.low Chain.bound_holds ok Chain.met.1 Chain.met.2 h1 h2 y z,
    against fun _ _ _ b n => within ok hk b n F P (S G l k.nb idle ok hi).2.1 (relaxes.2 G).2.1 (verdict_calls _) fun _ y z =>
      (unsigned_le tools Parts.low Chain.bound_holds ok Chain.met.1 Chain.met.2 h1 h2 y z).trans_eq (by rw [signing_eq, twice_eq])⟩
theorem hidden_of : Hidden := fun G l k idle ok hk hi _ h1 h2 => against fun A v M b n =>
  within ok hk b n F P (S G l k.nb idle ok hi).2.2 (relaxes.2 G).2.2 leaked_calls fun x y z =>
    signing_eq x A v M _ _ ▸ leaked_le tools Parts.low Chain.bound_holds ok Chain.met.1 Chain.met.2 h1 h2 leak_calls y z
end MoulinUnaided.Whole.Real
