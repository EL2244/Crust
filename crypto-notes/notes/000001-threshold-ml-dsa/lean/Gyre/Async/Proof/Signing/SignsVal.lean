import Gyre.Async.Proof.Arith.AheadRun
import Gyre.Async.Proof.Runs.RunTrue
import Gyre.Async.Proof.Signing.Run
import Common.Regularity.Proof.Ring
open Gyre.Async.Arith Common
noncomputable section
namespace Gyre.Async.Base.Wit
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.JoinRun Classical
attribute [local irreducible] stepsOn passing Arith.verify
section Fields
theorem ite_isSome {α : Type} {c : Prop} [Decidable c] (hc : c) (a : α) : (if c then some a else none).isSome = true := by
  rw [if_pos hc]; rfl
end Fields
theorem cut {y z : List Fq} {n} (h : y <+: z) (hn : y.length = n) : z.take n = y := by
  obtain ⟨_, rfl⟩ := h
  exact List.take_left' hn

end Gyre.Async.Base.Wit
