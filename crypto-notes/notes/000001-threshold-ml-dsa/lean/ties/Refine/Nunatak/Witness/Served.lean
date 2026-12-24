import Refine.Nunatak.Proof.Joins.Served
/-! # The game on the code with real batches has outside calls -/
namespace Refine.Nunatak.Witness

theorem wholeOutside : Nonempty Whole.Outside := (Engine.outside_any realOracles).elim fun C _ => ⟨C⟩
theorem defined : ∃ X, @Defined X := wholeOutside.elim fun C => ⟨C.sign, C.returns.1⟩

end Refine.Nunatak.Witness
