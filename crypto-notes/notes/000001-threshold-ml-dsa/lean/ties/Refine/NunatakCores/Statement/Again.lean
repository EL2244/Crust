import Refine.NunatakCores.Statement.Import
import Rust.NunatakCoresHolds.Funs
/-! # A holder's test of a string that comes again

Step 4 of Algorithm 5 in specs/nunatak-cores.md lets a holder answer Used with a report only if its share fits and the string holds its
stored vectors. That the caller has run take first, picks the share by kid and acts on the result is outside, and so is time. -/
noncomputable section
namespace Refine.NunatakCores.Again
open Aeneas Aeneas.Std Aeneas.Std.WP Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.key (Share)
open Common (Bytes)

/-- The share has admitted the keys, and the string is that of this share under any 64 bytes as the name of the split, which a share does not keep. Only take tests name and owner against kid. -/
def Sent (sh : Share) (k : seed_engine.keys.Keys) (b : Bytes) : Prop :=
  HasAdmitted sh k ∧ ∃ id : Bytes, id.length = 64 ∧ b = sentString sh id

/-- **holds returns on all bytes,** for a share that fits, with the result of this test on plain and sealed keys on all sets, and with
false on keys that name a family. A string passes on the share that take has given on it, with the same keys. -/
def Claim : Prop := Words64 →
  (∀ sh, FitShare sh → ∀ k (b : Slice U8),
    (Either k → nunatak_cores.import.holds.holds sh k b ⦃ r => (r = true ↔ Sent sh k (bytes b.val)) ⦄) ∧
    (k.tag.digest.val ≠ [] → nunatak_cores.import.holds.holds sh k b = .ok false)) ∧
  ∀ p owner held k o h pk b fresh sh, Either k → FewKeys h → nunatak_cores.import.take p (owner, held) (k, o, h) pk b fresh = .ok (.Ok sh) →
    nunatak_cores.import.holds.holds sh k b = .ok true

end Refine.NunatakCores.Again
