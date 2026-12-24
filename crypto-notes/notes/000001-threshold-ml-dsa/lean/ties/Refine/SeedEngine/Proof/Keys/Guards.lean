import Refine.SeedEngine.Statement.Guards
/-! # The panic of stream -/
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Result Rust seed_engine

theorem guards_holds : Guards := fun k s p => by
  unfold keys.Keys.stream
  simp [massert]

end Refine.SeedEngine.Proof
