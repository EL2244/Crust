import Refine.NunatakCores.Statement.Keygen
import Refine.NunatakCores.Statement.Party
/-! # Keys on a family of sets -/
namespace Refine.NunatakCores
open Aeneas Aeneas.Std Rust nunatak_cores Refine.SeedEngine

/-- **Keys that name a family are refused.** No share fits or reports on them, and no holder or plain key generation starts on them.
TakesString says the same of the import, and Begins of a maker on such keys with no seal. -/
def OffFamilies [nunatak_cores.Ext] : Prop := Words64 → ∀ k : seed_engine.keys.Keys, k.tag.digest.val ≠ [] →
  (∀ sh, key.Share.fits sh k = .ok false ∧ key.Share.report sh k = .ok none ∧ party.Party.new sh k = .ok (.Err .Order)) ∧
  ∀ p o h fresh, FewKeys h → keygen.Keygen.new p (k, o, h) fresh = .ok (.Err .Order)

end Refine.NunatakCores
