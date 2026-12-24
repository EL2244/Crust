import Refine.SeedEngine.Statement.Plan
/-! # Vectors in range -/
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Rust seed_engine Classical

/-- The test of reduced: residues under p for Short and else under q, F and P26 by coefficient, and wide values under P for P and
else under the large prime. Other vectors are not read. -/
def InRange (ring : Ring) : store.Data → Prop
  | .Residues l => if ring = .Short then RedS l.val else Red l.val
  | .F l => RedF l.val
  | .P l => RedPs l.val
  | .Wide l => if ring = .P then RedP l.val else Large.RedP l.val
  | _ => True

end Refine.SeedEngine.Batch
