import Gyre.Async.Witness.Keys.SignRun
open Gyre.Async.Game Common
noncomputable section
attribute [local irreducible] GaloisField
namespace Gyre.Async
namespace JoinRun.Kg
open Gyre.Async.Arith Gyre.Async.Game.Wit Gyre.Async.Coupling
open Gyre.Async.Base.Wit
open Gyre.Async.Base
open Gyre.Async.Game (K48)
open Gyre.Async.Wit48
attribute [local irreducible] Wit.ctx
variable [Pick]

theorem calm_used : ∃ (τ : State ℕ U) (h z : Sid ℕ U) (pub : Pub ℕ U) (y : U), Steps Wit.ctx .none .init τ ∧
    Has0 τ (.used h .pub 1 pub) ∧ Has0 τ (.held (.msg z 1 0)) ∧ Has0 τ (.result z 1 y) ∧ z.src.length = 3 ∧ z.committee = r4 ∧
    quiet.keyAt pubAt z = picked ∧
    Wit.ctx.stepVals .none h pub .pub (Wit.ctx.truePt h 0) = lifted (List.ofFn picked.t) ∧
    ∃ D, Sg.On z D ∧ Has0 τ (.used z (.w 0) 1 ⟨[D], [0], none, chainPre Wit.ctx z D 11 ++ chainPre Wit.ctx z D 11⟩) :=
  let ⟨τ, h, z, pub, y, hs, _, rest⟩ := calm_counted
  ⟨τ, h, z, pub, y, hs.steps, rest⟩
end JoinRun.Kg
end Gyre.Async
