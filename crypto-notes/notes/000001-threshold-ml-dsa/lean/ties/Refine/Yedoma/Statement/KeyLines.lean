import Refine.Yedoma.Statement.KeygenSafe
import Refine.Yedoma.Statement.Linked
/-! # The lines of key generation are the sums of their residues -/
noncomputable section
namespace Refine.Yedoma.Keygen
open Deal
open _root_.ExactSeeds (Fp)
open Common (Fq)

/-- **On tied replies the lines meet the premises of KeyForms.** A line modulo q is the row of its residues plus the offset, where the
residue of a late entry is its side or the number that its set entered. That these hold the source plus the opened value is not
claimed here. A line modulo p is the row of its sources plus the offset, if each set entered its source. -/
def KeyLines : Prop := ∀ (L : Layout) p n (V : Values), L.Laid p n → V.Tied n → ∀ x ∈ L.slots,
  (∀ l < x.long.count, (line L.dealing x.long V l : Fq) = L.dealing.row x.long (Entry.residue V V.long) l + L.code.offset 23) ∧
  (Entered L.dealing x.short V V.short → ∀ l < x.short.count,
    (line L.dealing x.short V l : Fp) = L.dealing.row x.short (Entry.drawn V.short) l + L.code.offset 10)

end Refine.Yedoma.Keygen
