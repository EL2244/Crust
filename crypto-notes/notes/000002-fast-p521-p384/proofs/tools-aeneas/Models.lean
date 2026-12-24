import Fastp.Funs
/-! Lists what the translation calls outside itself: Aeneas's library, and the models of FunsExternal. -/
open Lean
run_meta do
  let env ← getEnv
  let mut all : Std.HashMap Name Nat := {}
  for (n, c) in env.constants.toList do
    if env.getModuleFor? n == some `Fastp.Funs && c.isDefinition then
      for u in c.value!.getUsedConstants do
        let m := (env.getModuleFor? u).getD .anonymous
        if ((`Aeneas).isPrefixOf m || m == `Fastp.FunsExternal) && !(← Meta.isProp (← getConstInfo u).type) then all := all.insert u (all.getD u 0 + 1)
  for (u, k) in all.toArray.qsort (·.1.toString < ·.1.toString) do IO.println s!"{u} {(env.getModuleFor? u).get!} {k}"
