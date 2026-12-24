import Aggregate.Circuit.Proof.Fidelity.PinnedForced
import Aggregate.Circuit.Statement.Fidelity.OneMessagePinned
import Aggregate.Inner.Statement.OneMessageGame
import Aggregate.Outer.Proof.Decoder.Top
open Aggregate.Iop.Fidelity.Top

open Classical

namespace Aggregate.Iop.Fidelity.OneMessagePinned

open Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Fidelity.Shown Aggregate.Iop.Fidelity.PinsTie Aggregate.Iop.Inner
open Aggregate.Iop.Fidelity.Pinned (opened steps tied_unit parts_ok opened_eq rows_free half_free open_free)
open Aggregate.Iop.Fields (K E4)

theorem top_free {R : Type} [Field R] [Algebra K R] (X : Model K R) (φ : R →ₐ[K] E4)
    (u : (ℕ → K) → ℕ → K) (c : Pins.Cls) (S S' : Stack) (a b d e : List (Step K)) :
    innerSteps { X with U := u } φ (c.top false S) a b d e =
      innerSteps X φ (c.top true S') a b d e := rfl

theorem steps_unit (x : Row) (S : Stack) (u : (ℕ → K) → ℕ → K) :
    innerSteps (unit u) embAlg (x.c.top false S)
      (Rows.machineSteps (unit u) embAlg (x.tabs.rm Fields.β ∅ 0)) [drawE (unit u) embAlg 1 first]
      (BoolHalf.steps (unit u) embAlg x.c.n) (Opening.steps (unit u) embAlg x.c.sched) = Pinned.steps x := by
  unfold unit Pinned.steps
  rw [top_free limbs embAlg u x.c S ⟨0, 0, 4⟩, rows_free, half_free, open_free]
  rfl

theorem has_wide (x : Row) (bm : List K) (s : ℕ) (cl : List K) (m : List MessageClaim.Octet) (R) :
    x.Has (OneMessageInner.wide ((kind x).cls.head Top.clearAt bm s cl) m R) := ⟨rfl, _, _, rfl⟩

theorem before_kind : ∀ x ∈ classes, (kind x).cls.before = x.c.vk ++
    [(131075 :: x.c.par).length + (1 + 7 * 2 ^ x.c.capLog) + 2 ^ x.c.n / 64 + 1 + x.c.pad false + 2928] ++
      131075 :: x.c.par := by
  intro x hx
  rcases mem_classes hx with rfl | rfl | rfl <;> decide

end Aggregate.Iop.Fidelity.OneMessagePinned
