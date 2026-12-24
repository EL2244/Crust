import Refine.Yedoma.Statement.Import
import Rust.YedomaHanded.Funs
/-! # The digest beside a report

Section 8 of specs/yedoma.md has a holder send the digest of kid, its number and its stored vectors beside its report, and the owner
test it against the string in its store. That the callers read their stores, keep the digest on the private link and act on the result
is outside, and so is time. -/
noncomputable section
namespace Refine.Yedoma.Handed
open Aeneas Aeneas.Std Aeneas.Std.WP Rust yedoma Classical
open _root_.seed_engine (keys.Keys)
open Refine.SeedEngine (Words64 digest ended)
open Common (Bytes)

/-- The digest of a share. -/
def of (s : Share) : Bytes := digest "yedoma/handed" (bytes s.group.kid.val ++ le 1 s.me ++ s.vectors)
/-- The string ends with its digest and has the number j after 4,584 bytes, which are not read as a group, and before 64 more. d is the digest
of bytes 72 to 135, j and the rest before the ending digest. -/
def Matched (b : Bytes) (j : ℕ) (d : Bytes) : Prop := ∃ group label vectors : Bytes, group.length = 4584 ∧ label.length = 64 ∧ j < 256 ∧
  b = ended "yedoma/string" (group ++ le 1 j ++ label ++ vectors) ∧ d = digest "yedoma/handed" ((group.drop 72).take 64 ++ le 1 j ++ vectors)
open Import in
/-- **handed gives the digest of its share, and matched returns on all bytes** with the result of this test. The string of a split matches
the digest of the share that its holder has taken from it. -/
def Claim : Prop := Words64 →
  (∀ x s, IsShare x s → yedoma.import.handed.handed x ⦃ r => bytes r.val.val = of s ⦄) ∧
  (∀ (b : Slice U8) (j : Usize) (d : Slice U8),
    yedoma.import.handed.matched b j d ⦃ r => (r = true ↔ Matched (bytes b.val) j.val (bytes d.val)) ⦄) ∧
  ∀ p terms kems owner setup sk fresh l G, split p terms kems owner setup sk fresh = some (.ok l) → checked p terms.holders sk = .ok G →
    ∀ (k : keys.Keys) dealer, p.Fits k.terms → Recorded k dealer kems → k.name = setup → k.me.val < p.n → k.tag.digest.val = [] → p.Kind k →
      ∃ s, take p owner [] k dealer kems G.pk l[k.me.val]! = .ok s ∧ Matched l[k.me.val]! k.me.val (of s)

end Refine.Yedoma.Handed
