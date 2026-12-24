import Refine.SeedEngine.Statement.Keys
/-! # What draws and bundles need of keys -/
noncomputable section
namespace Refine.SeedEngine
open Aeneas Aeneas.Std Rust seed_engine

/-- One seed for each held set and one key for each crew, with sets among the holders and counts under the caps. -/
structure Keyed (k : keys.Keys) : Prop where
  valid : Valid k.terms
  me : k.me.val < k.terms.n.val
  seeds : k.seeds.val.length = k.sets.val.length
  sets : k.sets.val.length ≤ 2 ^ 22 ∧ ∀ U ∈ nats k.sets.val, U < 2 ^ k.terms.n.val
  covers : k.covers.val.length = k.crews.val.length
  crews : k.crews.val.length ≤ 2 ^ 31
/-- Keys on all sets are such keys, and so are keys on a family of at most 2^22 sets. -/
def KeysServe : Prop := (∀ k, Either k → Keyed k) ∧ ∀ F k, FitOn F k → F.sets.val.length ≤ 2 ^ 22 → Keyed k

end Refine.SeedEngine
