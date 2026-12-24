import Sylvanite.TCB.Traces.Core
/-! Two terms that lean/Meta/Instrument.lean must accept, and terms that it must refuse: operations on unbounded data, whose steps no
trace would show, and max and min, which choose by a value without a branch in the term. -/
open Lean Meta Elab Aeneas Aeneas.Std Result Sylvanite.Leak

def accepts (t : Term) : Command.CommandElabM Bool := Command.liftTermElabM do
  let e ← instantiateMVars (← Term.elabTermAndSynthesize t none)
  lambdaTelescope e fun _ b => try discard <| (Instrument.tr b).run {}; return true catch _ => return false
elab "refused " t:term : command => do if ← accepts t then throwError "accepted"
elab "accepted " t:term : command => do unless ← accepts t do throwError "refused"

accepted fun (a : Slice U64) (i : Usize) => Slice.index_usize a i
accepted fun (a b : U64) => (ok (decide (a < b)) : Result Bool)
refused fun (a b : List Nat) => (ok (decide (a = b)) : Result Bool)
refused fun (a b : List Nat) => (ok (a != b) : Result Bool)
refused fun (a b : List Nat) => (ok (a == b) : Result Bool)
refused fun (a b : List Nat) => (ok (decide (a < b)) : Result Bool)
refused fun (a b : U64) => (ok (max a b) : Result U64)
refused fun (a b : U64) => (ok (min a b) : Result U64)
refused fun (a b : Nat) => (ok (compare a b) : Result Ordering)
refused fun (a b : Nat) => (ok (a ^ b) : Result Nat)
