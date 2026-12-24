import Refine.Yedoma.Statement.Basics
import ExactSeeds.Shares.Statement.Forms
/-! # The public tests after the message

The tables of Mark and the count of hints (section 6 of specs/yedoma.md), on lists and in the words of the model. -/
noncomputable section
namespace Refine.Yedoma
open Aeneas Aeneas.Std Aeneas.Std.WP Rust yedoma Classical
open _root_.ExactSeeds (Fp G Hints Shut Decided BandPasses lift)
open _root_.ExactSeeds.Shares.Engine (tableRow mixed)
open Common (Vec Fq)

/-! ## On lists -/
/-- u gives a hint under the shift e, where w is the value of w₁. -/
def hinted (u : ℕ) (e : ℤ) (w : ℕ) : Bool := if 0 < e then (u : ℤ) < e else e < 0 ∧ G + e + (if w = 0 then 1 else 0) ≤ u
/-- The result of the count. -/
inductive Tally | closed | decided | band (sure : ℕ) (doubt : List ℕ)
def Tally.of : count.Count → Tally
  | .Closed => .closed
  | .Decided => .decided
  | .Band sure doubt => .band sure.val (nats doubt.val)
section Lists
variable (v : List ℕ) (e : List ℤ) (w : List ℕ)
/-- Whether the least and the greatest value under the opened value at place i give a hint, for masks up to R. -/
def ends (R i : ℕ) : Bool × Bool := (hinted (max (v[i]! - R) 197) e[i]! w[i]!, hinted (min v[i]! 523579) e[i]! w[i]!)
/-- The count on the reply v to Low. -/
def tally (R most : ℕ) : Tally :=
  let sure := (List.range v.length).countP fun i => (ends v e w R i).1 && (ends v e w R i).2
  let doubt := (List.range v.length).filter fun i => (ends v e w R i).1 != (ends v e w R i).2
  if (∃ x ∈ v, x < 197 ∨ 523579 + R < x) ∨ most < sure then .closed else if sure + doubt.length ≤ most then .decided else .band sure doubt
/-- The test on the reply m to Band, whose entry k is the mask at place k of doubt. -/
def Banded (sure : ℕ) (doubt m : List ℕ) (R most : ℕ) : Prop :=
  (∀ k < doubt.length, m[k]! ≤ R ∧ m[k]! ≤ v[doubt[k]!]!) ∧
    sure + ((List.range doubt.length).countP fun k => hinted (v[doubt[k]!]! - m[k]!) e[doubt[k]!]! w[doubt[k]!]!) ≤ most
end Lists

/-! ## Claims -/
/-- table marks the rows of the model's table that hold all entries, and lists the rows that are not constant, at most three. -/
def Tables : Prop := ∀ v : U32, v.val < 2 ^ 31 → count.table v ⦃ t =>
  (∀ h, t.full.val.testBit h ↔ h < 34 ∧ tableRow (v.val : Fp) h = Finset.range 32) ∧
  t.rows.val.map (·.1.val) = mixed (v.val : Fp) ∧ t.rows.val.length ≤ 3 ∧
  ∀ x ∈ t.rows.val, ∀ l, x.2.val.testBit l ↔ l ∈ tableRow (v.val : Fp) x.1.val ⦄

/-- hints, count and band return these values, on opened values under 2^31 and lists that reach far enough. -/
def CountCalls : Prop :=
  (∀ (u w : U32) (e : I32), u.val < 2 ^ 31 → count.hints u e w ⦃ b => b = hinted u.val e.val w.val ⦄) ∧
  ∀ (v w : Slice U32) (e : Slice I32) (R : U32) (most : Usize), (∀ x ∈ v.val, x.val < 2 ^ 31) → R.val < 2 ^ 30 →
    v.val.length ≤ e.val.length → v.val.length ≤ w.val.length →
    count.count v e w R most ⦃ c => Tally.of c = tally (nats v.val) (ints e.val) (nats w.val) R.val most.val ⦄ ∧
    ∀ (sure : Usize) (doubt : Slice Usize) (m : Slice U32), (∀ i ∈ doubt.val, i.val < v.val.length) →
      doubt.val.length ≤ m.val.length → sure.val + doubt.val.length ≤ Usize.max →
      count.band (v, e, w) (sure, doubt) m R most ⦃ b => (b = true ↔
        Banded (nats v.val) (ints e.val) (nats w.val) sure.val (nats doubt.val) (nats m.val) R.val most.val) ⦄

/-- The places in doubt, rising. -/
def doubtList (R : ℕ) (w1 : Vec 6 (ZMod 16)) (e : Vec 6 ℤ) (V : Vec 6 Fq) : List (Fin (6 * 256)) :=
  (ExactSeeds.doubt R w1 e (lift V)).sort (· ≤ ·)
/-- **The count is the model's.** A passing value hints as Hints says. The count closes, is decided or asks for Band as Shut and
Decided say, with the model's sure and doubtful places. The test of Band is BandPasses, and it also refuses a mask above its value. -/
def CountsAsModel : Prop :=
  (∀ (u : ℕ) (e : ℤ) (w : ZMod 16), 197 ≤ u → u ≤ 523579 → (hinted u e w.val = true ↔ Hints w e u)) ∧
  ∀ (R : ℕ) (w1 : Vec 6 (ZMod 16)) (e : Vec 6 ℤ) (V : Vec 6 Fq),
    let v := List.ofFn fun k => (V k).val
    let w := List.ofFn fun k => (w1 k).val
    let sure := (ExactSeeds.sure R w1 e (lift V)).card
    tally v (List.ofFn e) w R 55 = (if Shut R w1 e (lift V) then .closed else if Decided R w1 e (lift V) then .decided
      else .band sure ((doubtList R w1 e V).map (·.val))) ∧
    (R ≤ 523776 → ¬ Shut R w1 e (lift V) → ∀ m : Vec 6 Fq,
      (Banded v (List.ofFn e) w sure ((doubtList R w1 e V).map (·.val)) ((doubtList R w1 e V).map fun k => (m k).val) R 55 ↔
        BandPasses R w1 e (lift V) (lift m) ∧ ∀ k ∈ doubtList R w1 e V, (m k).val ≤ (V k).val))

end Refine.Yedoma
