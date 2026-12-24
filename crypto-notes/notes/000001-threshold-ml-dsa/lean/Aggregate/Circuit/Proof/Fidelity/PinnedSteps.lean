import Aggregate.Circuit.Proof.Fidelity.WalkMisc
import Aggregate.Circuit.Statement.Fidelity.Pinned
import Aggregate.Inner.Proof.GameBase.Shape
open Aggregate.Iop.Fields Aggregate.Iop.Inner Aggregate.Iop.Inner.Tables Aggregate.Iop.MessageClaim

open Classical

namespace Aggregate.Iop.Fidelity.Pinned

open Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Shown Aggregate.Iop.Fidelity.PinsTie Aggregate.Iop.InnerGame
open Aggregate.Iop.Fields (K E4)

noncomputable def bare (x : Row) : Statement := ((x.cls true).head Top.clearAt [] 0 []).on [] 0

theorem machine_bare (T : Tabs) (bm bm' : Finset ℕ) (s s' : ℕ) :
    machineRounds (T.rm β bm s) = machineRounds (T.rm β bm' s') := by
  unfold machineRounds Rm.lv1 Rm.cut Rm.hb Rm.l3
  simp only [Tabs.rm]

theorem first_bare (x : Row) (bm s clear) (ρ : MsgList) :
    firstBoundary (((kind x).cls.head (kind x).clearAt bm s clear).on ρ 0) = firstBoundary (bare x) := by
  simp only [firstBoundary, bare, kind, Head.on, Ran.Class.head]
  rw [machine_bare]

theorem rounds_bare (x : Row) (bm s clear) (ρ : MsgList) :
    innerRounds (((kind x).cls.head (kind x).clearAt bm s clear).on ρ 0) = innerRounds (bare x) := by
  simp only [innerRounds, boundaryAt, first_bare]
  simp only [bare, kind, Head.on, Ran.Class.head]

theorem steps_sound : ∀ x ∈ classes, Sound (kind x).len (kind x).steps := by decide +kernel

theorem steps_lead : ∀ x ∈ classes, (lead (kind x).steps).1 = 0 := by decide +kernel

theorem rounds_at : ∀ x ∈ classes, Walk.rounds (kind x).steps = innerRounds (bare x) := by decide +kernel

theorem sites_at : ∀ x ∈ classes, (sites 0 (kind x).len (kind x).steps).map (fun y => (y.1, y.2.1)) =
    (((outline x.pins (firstBoundary (bare x))).map Prod.fst).zipIdx.drop 2).map fun t => (t.2, t.1) := by
  decide +kernel

theorem steps_rounds : ∀ x ∈ classes, ∀ bm s clear (ρ : MsgList),
    s < 2 ^ ((kind x).cls.pins.n + 1) →
    Walk.rounds (kind x).steps = innerRounds (((kind x).cls.head (kind x).clearAt bm s clear).on ρ 0) :=
  fun x hx bm s clear ρ _ => (rounds_at x hx).trans (rounds_bare x bm s clear ρ).symm

theorem steps_sites : ∀ x ∈ classes, ∀ bm s clear (ρ : MsgList),
    s < 2 ^ ((kind x).cls.pins.n + 1) → ∀ b : Labels sorts,
    (sites 0 (kind x).len (kind x).steps).map (fun y => (y.1, y.2.1)) =
      ((trees b (((kind x).cls.head (kind x).clearAt bm s clear).on ρ 0)).zipIdx.drop 2).map
        fun t => (t.2, t.1.round) := by
  intro x hx bm s clear ρ _ b
  have e := outline_eq b (((kind x).cls.head (kind x).clearAt bm s clear).on ρ 0)
  rw [first_bare] at e
  have p : (((kind x).cls.head (kind x).clearAt bm s clear).on ρ 0).pins = x.pins := by
    simp only [kind, Head.on, Ran.Class.head, Row.cls]
  rw [p] at e
  rw [sites_at x hx, ← e, List.map_map, List.zipIdx_map, ← List.map_drop, List.map_map]
  rfl

end Aggregate.Iop.Fidelity.Pinned
