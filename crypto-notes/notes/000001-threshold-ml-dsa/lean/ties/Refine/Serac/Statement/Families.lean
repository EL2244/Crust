import Refine.Serac.Statement.Keygen
import Refine.Serac.Statement.Party
/-! # Keys on a family of sets -/
namespace Refine.Serac
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine

/-- **Keys that name a family are refused.** No share fits or reports on them, and no holder or key generation (on a list with FewKeys) starts on them.
TakesString says the same of a dealer's string. -/
def OffFamilies [serac.Ext] : Prop := Words64 → ∀ k : seed_engine.keys.Keys, k.tag.digest.val ≠ [] →
  (∀ sh, key.Share.fits sh k = .ok false ∧ key.Share.report sh k = .ok none ∧ party.Party.new sh k = .ok (.Err .Order)) ∧
  ∀ p h salt, NunatakCores.FewKeys h → (∀ o own, keygen.Keygen.new p (k, o, h) salt own = .ok (.Err .Order)) ∧
    keygen.Keygen.sealed p (k, h) salt = .ok (.Err .Order, k)

end Refine.Serac
