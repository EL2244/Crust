import Aggregate.Circuit.Proof.Fidelity.PinnedForced
import Aggregate.Circuit.Proof.Fidelity.PinnedSteps
import Aggregate.Circuit.Proof.Fidelity.VerifierFront
import Aggregate.Inner.Proof.BoolHalf.Wit
open Aggregate.Iop.Inner

open Classical Finset

namespace Aggregate.Iop.Fidelity.Pinned

open Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Shown Aggregate.Iop.Fidelity.PinsTie Aggregate.Iop.InnerGame
open Aggregate.Iop.Fields (K E4)

theorem tied_limbs : Top.Tied limbs embAlg Q.limb := tied_unit limbs.U

theorem kind_follows (hT : PinnedTablesStmt) {x : Row} (hx : x ∈ classes) (bm s clear ρ)
    (hs : s < 2 ^ (x.pins.n + 1)) (Row : Type) [Inhabited Row] (wd : Row → ℕ → K) :
    FollowsQ (innerQ wd Ran.e4 (((x.cls true).head Top.clearAt bm s clear).on ρ 0)) (steps x) := by
  have mem : (x.pins, x.tabs) ∈ pinnedClasses := has_all.1 ▸ List.mem_map_of_mem hx
  have has := (has_all.2 x hx).2 true Top.clearAt bm s clear ρ 0
  have ms := machine_free limbs embAlg x.tabs ((x.cls true).indices bm) s
  have fits : (((x.cls true).head Top.clearAt bm s clear).on ρ 0).Fits :=
    (hT _ mem ids₁ (((x.cls true).head Top.clearAt bm s clear).on ρ 0).l s (MessageClaim.word ρ) hs
      (filter_subset _ _) (class_all x hx true ⟨0, 0, 4⟩).1.1).1
  have ids : (((x.cls true).head Top.clearAt bm s clear).on ρ 0).ids₁ = ids₁ := rfl
  have hM : (((x.cls true).head Top.clearAt bm s clear).on ρ 0).M =
    x.tabs.rm Fields.β ((x.cls true).indices bm) s := rfl
  generalize ((x.cls true).head Top.clearAt bm s clear).on ρ 0 = Z at has fits ids hM
  obtain ⟨ag, -, -, ⟨-, hn, -⟩, -⟩ := agree_all x hx true ⟨0, 0, 4⟩ Z rfl has
  refine Top.inner_follows Q limbs embAlg Q.limb _ (x.cls true) Z _ _ _ _ Row wd tied_limbs fits ag
    (fun t => ?_) (Link.links_follow tied_limbs Z) (fun l₀ l₁ p₁ v₁ => ?_) fun a cs out => ?_
  · rw [← ms, ← hM]; exact (Rows.rows_all Q limbs embAlg Q.limb Z tied_limbs fits).2 t
  · rw [hn]; exact BoolHalf.half_steps K Q E4 limbs embAlg tied_limbs.named _ _ _ _ _ _ _
  · exact Opening.open_follows Q limbs Q.limb embAlg _ _ _ _ tied_limbs
      ((schedule_all x hx true Z has ids).2 Q limbs fun _ _ => rfl) Row _ wd _ out a cs

theorem kind_ok (hT : PinnedTablesStmt) {x : Row} (hx : x ∈ classes) : (kind x).Ok doms := by
  have c := class_all x hx true ⟨0, 0, 4⟩
  exact ⟨has_all.1 ▸ List.mem_map_of_mem hx, c.1.1, c.2.2.1.1, c.2.2.1.2, rfl, rfl, rfl, rfl, rfl,
    steps_sound x hx, steps_lead x hx, fun bm s clear ρ hs => ⟨steps_rounds x hx bm s clear ρ hs,
      steps_sites x hx bm s clear ρ hs, fun Row _ wd => kind_follows hT hx bm s clear ρ hs Row wd⟩⟩

end Aggregate.Iop.Fidelity.Pinned
