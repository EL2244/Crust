import NistP.Kernel.Parts
/-! # Plans for statements with a variable -/
namespace NistP.Kernel
open Isa.Kernel
open Lean Meta Elab

/-- `opened% e` proves `∀ x, p` by e, in which x has the name that the statement gives it. -/
elab "opened% " e:term : term <= t => forallBoundedTelescope t (some 1) fun xs t => do
  let p ← Term.elabTermEnsuringType e t
  Term.synthesizeSyntheticMVarsNoPostponing
  mkLambdaFVars xs (← instantiateMVars p)

end NistP.Kernel
