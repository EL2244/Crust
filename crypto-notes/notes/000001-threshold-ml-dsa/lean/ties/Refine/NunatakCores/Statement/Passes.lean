import Refine.NunatakCores.Statement.Layout
/-! # The engine takes the program of an admitted order -/
noncomputable section
namespace Refine.NunatakCores
open Aeneas Aeneas.Std Rust nunatak_cores Refine.SeedEngine

/-- **Each admitted order of at most 64 attempts gives a layout and a plan.** -/
def Passes : Prop := Words64 → ∀ p terms preparers o, Accepts p terms preparers o → attempts o ≤ 64 →
  ∃ L P, program p terms preparers o = .ok (.Ok (L, P))

end Refine.NunatakCores
