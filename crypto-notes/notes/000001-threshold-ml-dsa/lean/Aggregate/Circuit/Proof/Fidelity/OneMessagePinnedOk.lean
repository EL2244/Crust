import Aggregate.Circuit.Proof.Fidelity.OneMessagePinnedForced
import Aggregate.Circuit.Proof.Fidelity.OneMessagePinnedSteps
import Aggregate.Circuit.Proof.Fidelity.VerifierFront
import Aggregate.Circuit.Statement.Fidelity.OneMessage
import Aggregate.Inner.Proof.BoolHalf.Wit

open Classical Finset

namespace Aggregate.Iop.Fidelity.OneMessagePinned

open Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Shown Aggregate.Iop.Fidelity.PinsTie Aggregate.Iop.Inner Aggregate.Iop.InnerGame
open Aggregate.Iop.Fidelity.Pinned (steps tied_unit machine_free bare)
open Aggregate.Iop.Fields (K E4)

theorem follows {x : Row} (hx : x ∈ classes) {Z : Statement} (hH : x.Has Z) (hi : Z.ids₁ = ids₁)
    (hZ : Z.Fits) (Row : Type) [Inhabited Row] (wd : Row → ℕ → K) :
    FollowsQ (innerQ wd Ran.e4 Z) (steps x) := by
  have T : Top.Tied limbs embAlg Q.limb := tied_unit limbs.U
  obtain ⟨ha, -, -, ⟨-, hn, -⟩, -⟩ := agree_all x hx true ⟨0, 0, 4⟩ Z rfl hH
  have fits := (schedule_all x hx true Z hH hi).2 Q limbs T.word
  obtain ⟨-, bm, s, hM⟩ := hH
  refine Top.inner_follows Q limbs embAlg Q.limb _ _ Z _ _ _ _ Row wd T hZ ha (fun t => ?_)
    (Link.links_follow T Z) (fun l₀ l₁ p₁ v₁ => ?_)
    fun a cs out => Opening.open_follows Q limbs Q.limb embAlg _ _ _ _ T fits Row _ wd _ out a cs
  · rw [← machine_free limbs embAlg x.tabs bm s, ← hM]
    exact (Rows.rows_all Q limbs embAlg Q.limb Z T hZ).2 t
  · rw [hn]
    exact BoolHalf.half_steps K Q E4 limbs embAlg T.named _ _ _ _ _ _ _

theorem steps_sites : ∀ x ∈ classes, ∀ bm s clear (ρ : MessageClaim.MsgList) (b : Labels sorts),
    (sites 0 (kind x).len (kind x).steps).map (fun y => (y.1, y.2.1)) =
      ((trees b (((kind x).cls.head (kind x).clearAt bm s clear).on ρ 0)).zipIdx.drop 2).map
        fun t => (t.2, t.1.round) := by
  intro x hx bm s clear ρ b
  have e := outline_eq b (((Pinned.kind x).cls.head (Pinned.kind x).clearAt bm s clear).on ρ 0)
  rw [Pinned.first_bare] at e
  have p : (((Pinned.kind x).cls.head (Pinned.kind x).clearAt bm s clear).on ρ 0).pins = x.pins := rfl
  rw [p] at e
  rw [sites_at x hx, ← e, List.map_map, List.zipIdx_map, ← List.map_drop, List.map_map]
  rfl

theorem fair (hT : PinnedTablesStmt) {x : Row} (hx : x ∈ classes) : OneMessage.Fair doms (kind x) := by
  obtain ⟨⟨c1, -⟩, -, ⟨c2, c3⟩, -⟩ := class_all x hx false ⟨0, 0, 4⟩
  have mem : ((kind x).cls.pins, (kind x).cls.tabs) ∈ pinnedClasses := by
    rw [← has_all.1]; exact List.mem_map.2 ⟨x, hx, rfl⟩
  refine ⟨⟨mem, c1, c2, c3, rfl, rfl, rfl, rfl, rfl, steps_sound x hx, steps_lead x hx,
    fun bm s clear ρ hs => ⟨Pinned.steps_rounds x hx bm s clear ρ hs, steps_sites x hx bm s clear ρ,
      fun Row _ wd => ?_⟩⟩, ?_, Nat.le_add_left _ _, fun bm s clear m hs Row _ wd => ?_⟩
  · let Z := ((kind x).cls.head (kind x).clearAt bm s clear).on ρ 0
    exact follows (Z := Z) hx ⟨rfl, _, _, rfl⟩ rfl
      (hT _ mem (kind x).cls.ids₁ Z.l s Z.msg hs (filter_subset _ _) c1).1 Row wd
  · rcases mem_classes hx with rfl | rfl | rfl <;> decide
  · let Z := OneMessageInner.wide ((kind x).cls.head (kind x).clearAt bm s clear) m 0
    exact follows (Z := Z) hx (has_wide x bm s clear m 0) rfl
      (hT _ mem (kind x).cls.ids₁ Z.l s Z.msg hs (filter_subset _ _) c1).1 Row wd

end Aggregate.Iop.Fidelity.OneMessagePinned
