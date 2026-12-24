-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.Abs
import Refine.Flat203.Proof.Opening
import Rust.FlatVerifyRegistered.Funs.Opening
/-! # What the values of the opening stand for -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Aggregate.Iop Refine.Aggregate Refine.Flat aggregate_flat_verify_registered
open Aggregate.Iop.Inner.Open (Level)
open Aggregate.Iop.Fields (K)

/-- The layout of the code has these numbers, which lie in the ranges that the opening needs. -/
structure LayoutIs (x : pins.Layout) (y : Refine.Flat203.Layout) : Prop where
  slot : x.slot_bits.val = y.slotBits
  word : x.word_bits.val = y.wordBits
  row : x.row_slot_bits.val = y.rowSlotBits
  column : x.column_word_bits.val = y.columnWordBits
  blocks : x.word_blocks.val = y.blocks
  fits : y.rowSlotBits ≤ y.slotBits ∧ y.slotBits ≤ 20 ∧ y.columnWordBits ≤ y.wordBits ∧ y.wordBits ≤ 13 ∧ 1 ≤ y.blocks ∧
    y.blocks ≤ 2 ^ y.columnWordBits ∧ y.columns ≤ 12
/-- The claim of the code stands for c. -/
def OpenClaimIs (y : Refine.Flat203.Layout) (x : claims.Claim) (c : Refine.Flat203.Claim L) : Prop :=
  Pt IsL x.slot.val y.slotBits c.slot ∧ Pt IsL x.word.val y.wordBits c.word ∧ IsL x.value c.value ∧
    match x.bits with
    | .Eq b => ∃ bp, Pt IsL b.val 6 bp ∧ ∀ i < 64, c.bits i = eqv 6 bp i
    | .Word => ∀ i < 64, c.bits i = algebraMap K L (Fields.word (2 ^ i))
/-- The sizes of a code, and of the levels from a table of size variables on. -/
def CodeOk (size rate queries : ℕ) : Prop := 1 ≤ size + rate ∧ size + rate ≤ 31 ∧ 1 ≤ queries ∧ queries ≤ 128
@[inherit_doc CodeOk]
def LevelsOk : ℕ → List Level → Prop
  | size, [] => size ≤ 16
  | size, v :: vs => v.fold ≤ size ∧ v.fold ≤ 8 ∧ CodeOk (size - v.fold) v.rate v.queries ∧ LevelsOk (size - v.fold) vs
/-- The schedule lists the levels vs and the grinding values gs. -/
structure ScheduleIs (x : pins.Schedule) (vs : List Level) (gs : List ℕ) : Prop where
  count : x.levels.len.val = vs.length ∧ vs.length ≤ 3 ∧ gs.length = vs.length + 1
  levels : ∀ l (h : l < vs.length), ∃ v, x.levels.items.val[l]? = some v ∧ v.fold.val = vs[l].fold ∧
    v.log_inv_rate.val = vs[l].rate ∧ v.queries.val = vs[l].queries
  grinding : ∀ l (h : l < gs.length), ∃ b, x.grinding.items.val[l]? = some b ∧ b.val = gs[l] ∧ gs[l] ≤ 56

/-- The group of the code stands for G. -/
def GroupIs (y : Flat203.Layout) (x : opening.Group) (G : Flat203.Group L) : Prop :=
  Pt IsL x.rho.val (y.rows + y.columns) G.rho ∧ Pt IsL x.column.val y.columns G.column ∧
    IsL x.switch.val[0]! G.switch.1 ∧ IsL x.switch.val[1]! G.switch.2 ∧ IsL x.claim G.claim
variable [X : Ext] (c : Ctx)
/-- The tree that the code will query stands for t. -/
structure CommitIs (x : opening.Commitment) (t : Flat203.Commit (F := c.F) L) : Prop where
  tree : x.tree.val = t.tree (F := c.F)
  pos : t.tree (F := c.F) ≠ 0
  root : fn x.root = t.root (F := c.F)
  size : x.size.val = t.size (F := c.F)
  rate : x.log_inv_rate.val = t.rate (F := c.F)
  queries : x.queries.val = t.queries (F := c.F)
  width : x.width.val = t.width (F := c.F) (tape c)
  weights : Pt IsL x.weights.val (t.count (F := c.F)) (t.weight (F := c.F))
  code : CodeOk (t.size (F := c.F)) (t.rate (F := c.F)) (t.queries (F := c.F))
  count : 1 ≤ t.count (F := c.F) ∧ t.count (F := c.F) ≤ 2 ^ 12
/-- The set of queries stands for a. -/
structure AskedIs (x : opening.Set) (a : Flat203.Asked (F := c.F) L) : Prop where
  on : CommitIs c x.to (a.on (F := c.F))
  queries : x.queries.val.map (·.val) = a.xs (F := c.F)
  distinct : x.distinct.val.map (·.val) = Flat203.distinct (a.xs (F := c.F))
  rows : wds x.rows.val = a.rows (F := c.F)
  sibs : wds x.siblings.val = a.sibs (F := c.F)
  gamma : IsL x.gamma (a.gamma (F := c.F))
  last : IsL x.last_power (a.last (F := c.F))
  length : x.rows.length = x.distinct.length * x.to.width.val
  asked : x.queries.length = x.to.queries.val
  below : ∀ q ∈ a.xs (F := c.F), q < 2 ^ (a.on (F := c.F)).depth (F := c.F)
/-- The outside point stands for v. -/
def OutsideIs (x : opening.Outside) (v : L × L × ℕ) : Prop := IsL x.gamma v.1 ∧ IsL x.z v.2.1 ∧ x.size.val = v.2.2
/-- The state of the boundaries stands for o, with a point of total coordinates. -/
structure OpenedIs (total : ℕ) (x : opening.Opened) (o : Flat203.Opened (F := c.F) L) : Prop where
  claim : IsL x.claim (o.claim (F := c.F))
  size : x.size.val = o.size (F := c.F)
  point : Pt IsL x.point.val total (o.point (F := c.F))
  sets : List.Forall₂ (AskedIs c) x.sets.val (o.sets (F := c.F))
  outside : List.Forall₂ OutsideIs x.outside.val (o.outside (F := c.F))
  within : o.size (F := c.F) ≤ total ∧ (∀ a ∈ o.sets (F := c.F), (a.on (F := c.F)).size (F := c.F) ≤ total) ∧
    ∀ v ∈ o.outside (F := c.F), v.2.2 ≤ total

end Refine.FlatRegistered.Code
