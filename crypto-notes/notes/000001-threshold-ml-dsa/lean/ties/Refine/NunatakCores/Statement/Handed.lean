import Refine.NunatakCores.Statement.Import
import Rust.NunatakCoresHanded.Funs
/-! # The digest beside a report

Section 6 of specs/nunatak-cores.md has a holder send the digest of kid, its number and its stored vectors beside its report, and the owner
test it against the string in its store. That the callers read their stores, take the number from the record of the link, keep the digest on the private link and act on the result
is outside, and so is time. -/
noncomputable section
namespace Refine.NunatakCores.Handed
open Aeneas Aeneas.Std Aeneas.Std.WP Rust nunatak_cores Refine.SeedEngine Classical
open nunatak_cores.key (Share)
open Common (Bytes)

/-- The digest of a share. -/
def of (sh : Share) : Bytes := digest "nunatak-cores/handed" (bytes sh.group.kid.val ++ le 1 sh.me.val ++ vectors sh)
/-- The string ends with its digest, has the number j after 4,580 bytes in the place of a group and before a name, and d is the digest of its kid, j and the rest. -/
def Matched (b : Bytes) (j : ℕ) (d : Bytes) : Prop := ∃ group id rest : Bytes, group.length = 4580 ∧ id.length = 64 ∧ j < 256 ∧
  b = ended "nunatak-cores/string" (group ++ le 1 j ++ id ++ rest) ∧ d = digest "nunatak-cores/handed" ((group.drop 68).take 64 ++ le 1 j ++ rest)

/-- **handed gives the digest of its share, and matched returns on all bytes** with the result of this test. The string of a share, under
any name of a split, matches the digest of this share. -/
def Claim : Prop := Words64 →
  (∀ sh, FitShare sh → nunatak_cores.import.handed.handed sh ⦃ r => bytes r.val.val = of sh ⦄) ∧
  (∀ (b : Slice U8) (j : Usize) (d : Slice U8),
    nunatak_cores.import.handed.matched b j d ⦃ r => (r = true ↔ Matched (bytes b.val) j.val (bytes d.val)) ⦄) ∧
  ∀ sh (id : Bytes), FitShare sh → id.length = 64 → Matched (sentString sh id) sh.me.val (of sh)

end Refine.NunatakCores.Handed
