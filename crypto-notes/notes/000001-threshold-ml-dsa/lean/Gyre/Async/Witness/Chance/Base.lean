import Gyre.Async.Witness.Chance.Spec
import Gyre.Async.Witness.Keys.Trace
/-! # Shared definitions for the witnesses of the game with digests

This module collects definitions that several witnesses for the game with digests use. It defines `Ran`, which states
that some bounded game run on fixed tables accepts a list of actions and reaches a state in which a key holds a
nonempty list of messages. The module proves no claims. It only fixes the statements that the witnesses exhibit. -/
noncomputable section
namespace Gyre.Async.Digests.Witness
open Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Rename Gyre.Async.JoinRun.Kg Gyre.Async.Game.Wit Classical

attribute [local instance] Pick.zero
/-- Some bounded game `capped n g k` exists with the following property. Its game is built on the calm-run tables: public
data `pub0`, the table `ones` and zero for the remaining arguments. From the initial state, some list of actions is
accepted step by step and reaches a state `σ`. In `σ`, some key in `keysIn` holds a nonempty message list. -/
def Ran : Prop := ∃ n g k acts σ, let c := (capped n g k).game pub0 0 ones 0 0
  List.foldlM (accepted (capped n g k) 0 ones 0 0 c) .init acts = some σ ∧
    ∃ y ∈ (capped n g k).keysIn pub0 c σ, y.2 ≠ []
end Gyre.Async.Digests.Witness
