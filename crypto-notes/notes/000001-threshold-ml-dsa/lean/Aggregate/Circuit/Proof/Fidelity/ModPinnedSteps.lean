import Aggregate.Circuit.Proof.Fidelity.WalkMisc
import Aggregate.Circuit.Statement.Fidelity.Instance
import Aggregate.Inner.Proof.GameBase.Shape
open Aggregate.Iop.Fields Aggregate.Iop.Inner Aggregate.Iop.Inner.Tables Aggregate.Iop.InnerGame Aggregate.Iop.MessageClaim Aggregate.Iop.Mod.InnerGame

open Classical
open Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Walk
open Aggregate.Iop.Fidelity.Shown (sorts)
open Aggregate.Iop.Fidelity.PinsTie (Row)
open Aggregate.Iop.InnerGame (Labels firstBoundary boundaryAt machineRounds outline outline_eq)

namespace Aggregate.Iop.Mod.Fidelity.End

open Aggregate.Iop.Fields (K E4)

noncomputable def bare (x : Row) : Statement := (head (cls x) [] 0 []).on [] 0

theorem machine_bare (T : Tabs) (bm bm' : Finset ℕ) (s s' : ℕ) (L : ℕ → ℕ) :
    machineRounds ({ T.rm Fields.β bm s with len := L } : Rm K) =
      machineRounds ({ T.rm Fields.β bm' s' with len := L } : Rm K) := by
  unfold machineRounds Rm.lv1 Rm.cut Rm.hb Rm.l3
  simp only [Tabs.rm]

theorem first_bare (x : Row) (bm s clear) (ρ : MsgList) :
    firstBoundary ((head (cls x) bm s clear).on ρ 0).old = firstBoundary (bare x).old := by
  simp only [firstBoundary, bare, InnerGame.Head.on, pinnedInner, head, Statement.old]
  rw [machine_bare]

theorem rounds_bare (x : Row) (bm s clear) (ρ : MsgList) :
    innerRounds ((head (cls x) bm s clear).on ρ 0).old = innerRounds (bare x).old := by
  simp only [innerRounds, boundaryAt, first_bare]
  simp only [bare, InnerGame.Head.on, pinnedInner, head, Statement.old]

theorem steps_sound : ∀ x ∈ classes, Sound (kind x).len (kind x).steps := by decide +kernel

theorem steps_lead : ∀ x ∈ classes, (lead (kind x).steps).1 = 0 := by decide +kernel

theorem rounds_at : ∀ x ∈ classes, Walk.rounds (kind x).steps = innerRounds (bare x).old := by decide +kernel

theorem sites_at : ∀ x ∈ classes, (sites 0 (kind x).len (kind x).steps).map (fun y => (y.1, y.2.1)) =
    (((outline x.pins (firstBoundary (bare x).old)).map Prod.fst).zipIdx.drop 2).map fun t => (t.2, t.1) := by
  decide +kernel

theorem steps_rounds {x : Row} (hx : x ∈ classes) (bm s clear) (ρ : MsgList) :
    Walk.rounds (kind x).steps = innerRounds ((head (cls x) bm s clear).on ρ 0).old :=
  (rounds_at x hx).trans (rounds_bare x bm s clear ρ).symm

theorem drop_modify {α β : Type} (f : α → α) (l : List α) (g : α × ℕ → β) :
    ((l.modifyHead f).zipIdx.drop 2).map g = (l.zipIdx.drop 2).map fun t => g t := by
  cases l <;> rfl

theorem steps_sites {x : Row} (hx : x ∈ classes) (bm s clear) (ρ : MsgList) (b : Labels sorts) :
    (sites 0 (kind x).len (kind x).steps).map (fun y => (y.1, y.2.1)) =
      ((InnerGame.trees b ((head (cls x) bm s clear).on ρ 0)).zipIdx.drop 2).map
        fun t => (t.2, t.1.round) := by
  have e := outline_eq b ((head (cls x) bm s clear).on ρ 0).old
  rw [first_bare] at e
  have p : ((head (cls x) bm s clear).on ρ 0).old.pins = x.pins := rfl
  rw [p] at e
  rw [InnerGame.trees, drop_modify]
  rw [sites_at x hx, ← e, List.map_map, List.zipIdx_map, ← List.map_drop, List.map_map]
  rfl

end Aggregate.Iop.Mod.Fidelity.End
