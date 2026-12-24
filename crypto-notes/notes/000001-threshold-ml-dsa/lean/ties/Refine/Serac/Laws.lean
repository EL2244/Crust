import Refine.Serac.Statement.Tables
import Refine.NunatakCores.Laws
/-! # The sums of the builder -/
namespace Refine.Serac.Laws
open Aeneas Aeneas.Std Result Rust serac Refine.SeedEngine.Laws

/-- The builder meets Summing in each lane l of a record in the clear that is true of the gates and rows of its program. -/
def Sums : Prop := ∀ x u l,
  Summing nunatak_cores.circuit.Builder.Insts.SeracTablesSumsWirePublic (TrueOf x u ·.program) (x ·.val l) (u ·.val l)

theorem sums : Sums := fun x u l => ⟨NunatakCores.Laws.gates x u l, fun _ _ _ _ _ e g => by
  obtain ⟨p, e, rfl⟩ := wraps e
  obtain ⟨v, a, h⟩ := (calls _ _).2.2.2.2.1 _ _ e
  exact (h.true g).imp_right (· l _ (by rw [gate, a]; rfl))⟩

end Refine.Serac.Laws
