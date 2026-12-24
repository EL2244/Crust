import Refine.NunatakCores.Statement.Circuit
import Refine.SeedEngine.Laws.Places
/-! # The gates of the builder -/
namespace Refine.NunatakCores.Laws
open Aeneas Aeneas.Std Result Rust nunatak_cores Refine.SeedEngine.Laws

/-- The builder is lawful in each lane l of a record in the clear that is true of the gates and rows of its program. -/
def Gates : Prop := ∀ x u l, Lawful circuit.Builder.Insts.Nunatak_coresCircuitGatesWirePublic (TrueOf x u ·.program) (x ·.val l) (u ·.val l)

theorem gates : Gates := fun x u l => by
  constructor <;> intros <;> rename_i e g <;> obtain ⟨p, e, rfl⟩ := wraps e
  · exact (((calls _ _).1 _ _ e).true g).imp_right (· l _ rfl)
  · exact (((calls _ _).2.1 _ e).true g).imp_right (· l _ rfl)
  · exact (((calls _ _).2.2.1 _ _ e).true g).imp_right (· l _ rfl)
  · exact (((calls _ _).2.2.2.1 _ _ e).true g).imp_right (· l _ rfl)
  · exact (((places _ _ _ _ rfl).1 _ e).true rfl g).imp_right fun h => by simpa using (h l).symm

end Refine.NunatakCores.Laws
