import NistP.Kernel.Points
import NistP.Kernel.Programs
import NistP.Kernel.Places
import Mathlib.Data.Nat.ModEq
import Isa.Kernel.Executor
import NistP.Kernel.Ours
import Isa.Kernel.Found
import NistP.Kernel.RecordSafe
import NistP.Kernel.Runs
import NistP.Kernel.Adx
import NistP.Kernel.Ifma
import NistP.Kernel.Avx
import NistP.Kernel.Orders
import NistP.Kernel.LateDoubles
import NistP.Kernel.FlatSound
/-! # The checker of `Strict` on tables: its copies for the kernel -/
namespace NistP.Kernel.Flat
open Isa.Kernel
open Isa Isa.Sym

set_option maxRecDepth 100000

open Lean in
run_meta do      -- a second name for `stepL`, whose copy gets closed alternatives
  let d ← getConstInfoDefn ``stepL
  addDecl <| .defnDecl { d with name := `NistP.Kernel.Flat.stepL0, all := [`NistP.Kernel.Flat.stepL0] }

kernelize stepL0
close_matches stepL0.k
noncomputable def stepL.k := @stepL0.k.c
theorem stepL.k_eq : @stepL.k = @stepL := stepL0.k.c_eq.trans stepL0.k_eq

kernelize stepF
kernelize addLine
kernelize startT
kernelize finalT

open Lean Meta in
/-- The meanings of the table of a program are its table of meanings. -/
def meaningsHandler : Handler := fun _ g e => do
  let #[.const (.str pn "trie") _] := e.getAppArgs | return false
  let some (_, _, v) := (← instantiateMVars (← g.getType)).eq? | return false
  unless v.isMVar && (← getEnv).contains (pn ++ `sems_eq) do return false
  v.mvarId!.assign (mkConst (pn ++ `sems))
  g.assign (← mkEqSymm (mkConst (pn ++ `sems_eq)))
  return true

initialize handlers.modify (·.insert ``Trie.meanings meaningsHandler)

end NistP.Kernel.Flat
