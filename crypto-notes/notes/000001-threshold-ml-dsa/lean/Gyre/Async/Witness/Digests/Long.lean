import Gyre.Async.Statement.Game.Digests
import Gyre.Async.Witness.Keys.Def
open Gyre.Async.Game
noncomputable section
namespace Gyre.Async.Digests.Long
open Gyre.Async.Arith Gyre.Async.JoinRun Gyre.Async.Basic Gyre.Async.Rename Gyre.Async.Game.Wit Classical
open Gyre.Async.Base.Wit
open Gyre.Async.Base
open Gyre.Async.Wit48
theorem key_zero (s : Sid ℕ U) (l y : ℕ) : (Ctx.keyOf (constKeys s (0 : U)) l).getD y 0 = 0 := by
  simp only [Ctx.keyOf, constKeys, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split
  · cases y <;> simp [List.getElem?_replicate]; split <;> rfl
  · rfl
theorem interp_zero (f h : ℕ) (s : Sid ℕ U) (l : ℕ) :
    nodes.interp (List.range (f + 1)) ((Ctx.keyOf (constKeys s (0 : U)) l).getD · 0) h = 0 := by
  simp only [key_zero]
  simp [Nodes.interp]
variable [Pick]
theorem plain_ones : plain ones = ones := funext fun x => by cases x <;> rfl
theorem ctx_eq : quiet.game pubAt Pick.H ones 0 0 = Wit.ctx ∧ Wit.ctx.I = nodes := ⟨rfl, rfl⟩
end Gyre.Async.Digests.Long
