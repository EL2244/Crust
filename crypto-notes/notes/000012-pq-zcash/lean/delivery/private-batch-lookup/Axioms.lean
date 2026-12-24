import LookupBox
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut n : Nat := 0; let mut ax : NameSet := {}
  for (c, i) in env.constants.toList do
    if ((`LookupBox).isPrefixOf c || (`CheckedPass).isPrefixOf c) && !c.isInternal then
      if i.isTheorem then n := n + 1
      for a in (← collectAxioms c) do ax := ax.insert a
  logInfo m!"theorems {n}; axioms {ax.toList}"
