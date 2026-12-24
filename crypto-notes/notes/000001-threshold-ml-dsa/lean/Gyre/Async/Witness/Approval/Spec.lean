import Gyre.Async.Statement.Game.Approval
/-! # A witness that `Backed` can hold in the game

This module states `BothSides`. It says that some setup with `Ok` and some game built from it reach a state where a
key has a message that is `Backed` and a message that is not `Approved`. Reachability is taken in the asynchronous
model on any tables. An earlier run supplies such a state. The statement does not require the game's caps or its
renaming of actions. The second clause holds in every state, since a state holds finitely many approvals. So
`BothSides` shows only that `Backed` can hold. The module gives no witness that separates `Approved` from `Backed`. It
also gives no run of the game with digests in which `fails` holds with probability above 0. `Occurs` of Witness/Chance/Spec gives one. -/
open Common
noncomputable section
namespace Gyre.Async.Approval
open Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Join

/-- Some setup `p` over `GaloisField q 48` satisfies `p.Ok`, and its game `p.game u H τ υ π` reaches a state `σ` from
`.none`. In `σ`, a key `y` in `p.keysIn` has a message that is `Backed` and a message that is not `Approved`. The last
clause holds in every state. -/
def BothSides : Prop := ∃ (p : Game.Setup (GaloisField q 48)) (u τ υ π H : _) (σ : State ℕ _), p.Ok ∧
  (p.game u H τ υ π).Reachable .none σ ∧ ∃ y ∈ p.keysIn u (p.game u H τ υ π) σ,
    (∃ msg, Backed p u (p.game u H τ υ π) σ y.1 msg) ∧ ∃ msg, ¬ Approved p u (p.game u H τ υ π) σ y.1 msg
end Gyre.Async.Approval
