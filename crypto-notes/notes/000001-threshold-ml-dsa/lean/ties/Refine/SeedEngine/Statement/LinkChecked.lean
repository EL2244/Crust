import Refine.SeedEngine.Statement.LinkJoined
import Refine.SeedEngine.Statement.HonestCheck
/-! # The rows and the gap of the link, as the check reads them

These claims read no code. They give the premises of the claims on an honest check for the lines and the tested wire of the link. -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Rust seed_engine Finset Classical
open seed_engine.program hiding Ring Unit

/-- **The rows of a dealer are those of its two lines**, one for left times right less the claim, and one with no slot for the last row. -/
def RowsInLines : Prop := ∀ P y g χ v, RowsApart P → ∀ d ∈ dealers P, ∀ L L' : Line, L.form.star = none → L'.form.star = none →
  L.ring = .K → L.form.products.val = [(d.left, d.right)] → L.form.linear = none → L.wire = some d.claims → L.public = none →
  L'.ring = .K → L'.form.products.val = [] → L'.form.linear = some d.last → L'.wire = none → L'.public = none →
  let x := rowsOf P y g χ v
  (RowsHold x.points d ↔ (∀ i < d.depth.val, Check.row Check.checkK x L i = 0) ∧
    ∑ s ∈ range P.terms.slots.val, Check.row Check.checkK x L' s = 0)
/-- **The gap vanishes on points.** Let all sides stand in the first κ slots, let ties and notes be true on v, and let the wires of the
holders in S share those of v with degree f. Typed and SidesThere admit no tie modulo p, so this has no case on a plan with such a
tie, and the second half speaks of no tie. -/
def GapVanishes : Prop := ∀ P y (x : ℕ → Mem) v S f κ, LinkOk P → Typed P v → SidesThere P v → NotesTrue P y v →
  (∀ j ∈ members S, (x j).publics = v.publics) →
  let On (w s : ℕ) := Shares P (node P w).ring (node P w).count.val s S f (fun j => (x j).points w) (v.points w)
  (∀ d ∈ dealers P, ∀ w ∈ nuWires d, On w 0) → 1 ≤ κ →
  (∀ i < P.ties.val.length, ∀ w ∈ sides P i, On w (node P w).slot.val ∧ (node P w).slot.val < κ) →
  (TiesHold P y v 0 → Check.Vanish Check.pointF Check.slotF S f κ 1 fun j => (linkGap P y (x j) 0 κ).fs) ∧
  (TiesHold P y v 1 → Check.Vanish (fun j => inP (pointS j)) (fun s => inP (-s)) S f κ 1 fun j => (linkGap P y (x j) 1 κ).ts)
/-- **A party that deals once** runs each step of a dealer on its own entry alone. -/
def DealsOnce : Prop := ∀ P, ((dealers P).map (·.owner.val)).Nodup → ∀ d ∈ dealers P, ∀ f x, asDealer P d.owner.val f x = f x d

/-- All claims of this file. -/
def LinkChecked : Prop := RowsInLines ∧ GapVanishes ∧ DealsOnce

end Refine.SeedEngine.Batch
