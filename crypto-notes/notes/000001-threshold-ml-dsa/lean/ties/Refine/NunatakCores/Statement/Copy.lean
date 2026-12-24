import Refine.NunatakCores.Statement.Import
import Rust.NunatakCoresCopy.Funs
/-! # The owner's stored keys, and the test of its copy

The owner stores its secret key and the key of its links with a digest each, and section 6 of specs/nunatak-cores.md has it test its stored
copy of the secret key by step 1 of the import and on the tr of its record. That the caller forms each digest once, reads the copy from its
store and acts on the result is outside, and so is what a fault in the store can reach. -/
noncomputable section
namespace Refine.NunatakCores.Copy
open Aeneas Aeneas.Std Aeneas.Std.WP Rust nunatak_cores Refine.SeedEngine Classical
open Fips204 (ml65 skDecode)

/-- **keep and keep_link append the digest, and read_link and test_copy return on all bytes.** read_link gives the key under its digest. Under a
row test_copy passes exactly a stored key that ends with its digest, passes the tests of step 1 on a key, as in Splits, and holds this tr. It tests no terms. -/
def Claim : Prop := Words64 →
  (∀ key : Slice U8, key.val.length < 2 ^ 63 →
    nunatak_cores.import.copy.keep key ⦃ r => bytes r.val.val = ended "nunatak-cores/owner-key" (bytes key.val) ⦄ ∧
    nunatak_cores.import.copy.keep_link key ⦃ r => bytes r.val.val = ended "nunatak-cores/link-key" (bytes key.val) ⦄) ∧
  (∀ kept : Slice U8, nunatak_cores.import.copy.read_link kept ⦃ r =>
    if Untorn "nunatak-cores/link-key" (bytes kept.val) then ∃ key, r = .Ok key ∧ bytes key.val = bodyOf (bytes kept.val) else r = .Err .Malformed ⦄) ∧
  ∀ (p : profile.Profile) (kept : Slice U8) (tr : Array U8 64#usize), nunatak_cores.import.copy.test_copy p kept tr ⦃ r => r =
    if ¬ Row p then .Err .Order else if ¬ KeptKey (bytes kept.val) then .Err .Malformed
    else if (skDecode ml65 (bodyOf (bytes kept.val))).tr = bytes tr.val then .Ok () else .Err .Order ⦄

end Refine.NunatakCores.Copy
