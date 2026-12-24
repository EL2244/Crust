import Refine.Yedoma.Statement.Import
import Rust.YedomaHolds.Funs
/-! # A holder's test of a string that comes again

Step 3 of the import in section 8 of specs/yedoma.md lets a holder answer Used with a report only if its share fits and the string
holds its stored vectors. That the caller has run take first, picks the share by kid and acts on the result is outside, and so is time. -/
noncomputable section
namespace Refine.Yedoma.Again
open Aeneas Aeneas.Std Aeneas.Std.WP Rust yedoma Classical
open _root_.seed_engine (keys.Keys)
open Refine.SeedEngine (Words64 Either ended)
open Common (Bytes)

/-- The share fits the keys, and the string is that of this share under some name of a split, which a share does not keep. -/
def Holds (s : Share) (k : keys.Keys) (b : Bytes) : Prop :=
  s.Fits k ∧ ∃ split : Bytes, split.length = 64 ∧ b = ended "yedoma/string" (s.group.bytes ++ le 1 s.me ++ split ++ s.vectors)
open Import in
/-- **holds returns on all bytes,** with the result of this test on well-formed plain and sealed keys on all sets, and with false on keys that name a
family. The string of a split passes on the share that its holder has taken from it. -/
def Claim : Prop := Words64 →
  (∀ x s, IsShare x s → ∀ (k : keys.Keys) (b : Slice U8),
    (Either k → yedoma.import.holds.holds x k b ⦃ r => (r = true ↔ Holds s k (bytes b.val)) ⦄) ∧
    (k.tag.digest.val ≠ [] → yedoma.import.holds.holds x k b ⦃ r => r = false ⦄)) ∧
  ∀ p terms kems owner setup sk fresh l G, split p terms kems owner setup sk fresh = some (.ok l) → checked p terms.holders sk = .ok G →
    ∀ (k : keys.Keys) dealer, p.Fits k.terms → Recorded k dealer kems → k.name = setup → k.me.val < p.n → k.tag.digest.val = [] → p.Kind k →
      ∃ s, take p owner [] k dealer kems G.pk l[k.me.val]! = .ok s ∧ Holds s k l[k.me.val]!

end Refine.Yedoma.Again
