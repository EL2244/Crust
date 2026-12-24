import Moulin.Hear
/-! Disputes between two parties that follow the specification, whatever the others do. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO Fields MM Spec Classical

/-- Parties i and j of the committee c hold stored shares x and y of one name with one key of the pair. A claim of i on j is never answered
by the key. The note for j in a claim or row of i, and a pass of i on another party l, are the notes that j tests; both rows hold one
fingerprint; on a note of i, j answers witness and held with 1, and it shows the key if the value and the fingerprint in the claim are true. -/
def Heard : Prop := ∀ (o : Ops) (c : Cmt) (d : Nat) (i j : Place) (x y : File), j ∈ fellows c i → i ∈ fellows c j → x.name = y.name →
  x.pk j = y.pk i →
  let u := (fellows c i).idxOf j; let n := (fellows c i).length; let note := fun dg who => noteOf o (y.pk i) (pubH o (.ctx d y.name dg)) i j who
  let row := outOf (disputeCall o c d i x .row)
  (∀ st tk, outOf (disputeCall o c d i x (.accuse st tk)) ≠ [] → cut (outOf (disputeCall o c d i x (.accuse st tk))) (32 * u) 32 = note (pubH o (.claim st)) i ∧
    ∀ slots, outOf (disputeCall o c d j y (.show st slots)) = []) ∧
  (cut row (64 * u) 64 = cut (outOf (disputeCall o c d j y .row)) (64 * (fellows c j).idxOf i) 64 ∧
    cut row (64 * n + 32 * u) 32 = note (pubH o (.rowd y.name i (tab n fun v => cut row (64 * v) 64))) i) ∧
  (∀ l dg t, (outOf (disputeCall o c d i x (.witness l j dg t))).head? = some 1 → outOf (disputeCall o c d i x (.witness l j dg t)) = 1 :: note dg l) ∧
  (∀ dg l, l ≠ i → l = j ∨ l ∈ fellows c j → (outOf (disputeCall o c d j y (.witness i l dg (note dg i)))).head? = some 1) ∧
  (∀ dg slots, slots i = note dg i → outOf (disputeCall o c d j y (.held i dg slots)) = [1]) ∧
  ∀ (st : Claim) slots, st.name = y.name → st.i = i → st.j = j → st.Form → Printed o (y.pk i) st → Agrees o (y.pk i) st →
    slots i = note (pubH o (.claim st)) i → outOf (disputeCall o c d j y (.show st slots)) = y.pk i
end Threshold.Moulin.Hon
