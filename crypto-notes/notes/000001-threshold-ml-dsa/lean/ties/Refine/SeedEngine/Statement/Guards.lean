import Refine.SeedEngine.Statement.Keys
/-! # A test that ends in a panic -/
namespace Refine.SeedEngine
open Aeneas Aeneas.Std Rust seed_engine

/-- stream panics on the own number. -/
def Guards : Prop := ∀ (k : keys.Keys) s p, keys.Keys.stream k k.me s p = .fail .assertionFailure

end Refine.SeedEngine
