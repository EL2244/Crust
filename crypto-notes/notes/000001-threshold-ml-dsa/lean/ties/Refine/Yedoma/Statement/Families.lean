import Refine.Yedoma.Statement.Keygen
import Refine.Yedoma.Statement.Party
/-! # Keys on a family of sets -/
namespace Refine.Yedoma
open Aeneas Aeneas.Std Rust yedoma

/-- **Keys that name a family are refused.** No share fits or reports on them, and no holder or plain key generation (on a list within FewKeys) starts on them. Keygen::sealed has
no such test. The engine seals keys on all sets alone (Loads and Attaches in Refine.SeedEngine, and its sealed set-up takes no family). -/
def OffFamilies : Prop := SeedEngine.Words64 → ∀ [Engine] (k : seed_engine.keys.Keys), k.tag.digest.val ≠ [] →
  (∀ x, key.Share.fits x k = .ok false ∧ key.Share.report x k = .ok none ∧ party.Party.new x k = .ok (.Err .Order)) ∧
  ∀ c dealer kems fresh, FewKeys kems → keygen.Keygen.new c (k, dealer, kems) fresh = .ok (.Err .Order)

end Refine.Yedoma
