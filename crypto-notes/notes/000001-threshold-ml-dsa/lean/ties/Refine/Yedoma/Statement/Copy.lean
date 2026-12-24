import Refine.Yedoma.Statement.Import
import Rust.YedomaCopy.Funs
/-! # The owner's test of its copy

Section 8 of specs/yedoma.md has the owner store its secret key with a digest, and test this copy by the digest, by step 1 of the import
and on the tr of its record. That the caller forms the digest once, reads the copy from its store and acts on the result is outside. -/
noncomputable section
namespace Refine.Yedoma.Copy
open Aeneas Aeneas.Std Aeneas.Std.WP Rust yedoma Classical
open _root_.seed_engine (Abort)
open Refine.SeedEngine (Matches Words64 ended)
open Common (Bytes)

/-- The tests of Import.splitKept on the profile and the stored key, and the comparison with tr. -/
def test (p : Profile) (b tr : Bytes) : Except Abort Unit :=
  let sk := b.take (b.length - 64)
  if ¬ p.Valid then .error .Order else if b ≠ ended "yedoma/kept" sk then .error .Malformed else if sk.length ≠ 4032 then .error .Malformed else
    (Import.checked p (tagOf []) sk).bind fun G => if G.tr = tr then .ok () else .error .Order
/-- **keep ends a key with its digest, and test_copy returns on all bytes** with the result of these tests. On what keep gave the split acts as on the bare key. The holders, which the call does not take, change no result of checked. -/
def Claim : Prop := Words64 →
  (∀ sk : Slice U8, sk.val.length < 2 ^ 32 → yedoma.import.copy.keep sk ⦃ r => bytes r.val.val = ended "yedoma/kept" (bytes sk.val) ⦄) ∧
  (∀ (c : profile.Profile) (sk : Slice U8) (tr : Tag),
    yedoma.import.copy.test_copy c sk tr ⦃ r => Matches (fun _ _ => True) r (test (.of c) (bytes sk.val) (bytes tr.val)) ⦄) ∧
  (∀ p terms kems owner setup sk fresh,
    Import.splitKept p terms kems owner setup (ended "yedoma/kept" sk) fresh = Import.split p terms kems owner setup sk fresh) ∧
  ∀ p holders sk, Import.checked p holders sk = (Import.checked p (tagOf []) sk).map ({ · with holders })

end Refine.Yedoma.Copy
