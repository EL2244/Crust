import Refine.Serac.Proof.Passes
/-! # The engine takes the programs -/
namespace Refine.Serac.Main
theorem passes [serac.Ext] : Passes := Proof.passes_holds
end Refine.Serac.Main
