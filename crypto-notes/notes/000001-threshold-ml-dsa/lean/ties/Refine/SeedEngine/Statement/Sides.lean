import Refine.SeedEngine.Statement.Terms
import Refine.SeedEngine.Statement.ShortRing
/-! # The wires that the sides of a dot read -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Rust seed_engine
open seed_engine.program hiding Ring Unit

/-- Wire w of the store holds the points x, of bits or modulo p. -/
def HasBits (m : ℕ) (s : store.Store) (w : Wire) (x : List K) : Prop :=
  x.length < cap ∧ ∃ l, s.points.val[w.val]? = some (.Words l) ∧ Planes m m x.length l.val x
def HasShort (s : store.Store) (w : Wire) (x : List Fs) : Prop :=
  x.length < cap ∧ ∃ l, s.points.val[w.val]? = some (.Residues l) ∧ RedS l.val ∧ l.val.map resS = x

end Refine.SeedEngine.Batch
