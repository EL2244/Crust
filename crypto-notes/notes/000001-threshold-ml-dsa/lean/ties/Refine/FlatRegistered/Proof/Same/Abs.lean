-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Own.Reader
import Refine.Flat.Proof.Held
import Refine.Flat.Statement.Tables
/-! # What the values that pass between the steps stand for -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Aggregate.Iop Aggregate.Iop.Inner Refine.Aggregate Refine.Flat Refine.Flat.Tape aggregate_flat_verify_registered
open Aggregate.Flat (cat eqR)
variable [X : Ext]

/-- The result of the rounds over the primes, with n bits of a slot and db bits of a digit. -/
structure RoundsIs (r : primes.Rounds) (n db : ℕ) (dig : Bool) (start : Fp → Fp) (x : Points Fq Fp) : Prop where
  xs : Pt IsF r.ring.slot.val n x.xs
  xu : Pt IsF r.ring.coefficient.val 8 x.xu
  rho : Pt IsF r.transform.val 8 x.rho
  claim : IsF r.ring_claim x.claim
  digest : dig → Pt IsG r.digest.slot.val n x.ys ∧ Pt IsG r.digest.coefficient.val 8 x.yu ∧ Pt IsG r.digit.val db x.yg ∧
    IsG r.ring_point x.rho' ∧ ∃ u v, IsG r.digest_from_ct u ∧ IsG r.digest_rest v ∧ x.claim' = u * start x.rho' + v
  plain : ¬ dig → r.digest.slot.val = [] ∧ r.digest.coefficient.val = [] ∧ r.digit.val = []

/-- The tables of the first d bases. -/
def GenIs (g : link.plain.Generators) (d : ℕ) (η : ℕ → L) : Prop :=
  g.tables.length = d ∧ ∀ t < d, Pt IsL g.tables.val[t]!.val (256 * 11) fun i => η t ^ (i % 256 * 256 ^ (i / 256))
/-- The rows of the link, count of them, hold the numbers V. -/
def RowsIs {N : Usize} (rows : List (Array U64 N)) (count : ℕ) (V : ℕ → ℕ → ℕ) : Prop :=
  rows.length = count ∧ ∀ y < count, ∀ t < dq + dp, rows[y]!.val[t]!.val = V y t
/-- A claim on bits, with its points on n bits of a slot, on the words of the block and on bits. -/
def BitsIs (b : link.BitClaim) (n : ℕ) (pl wp bp : ℕ → L) (v : L) : Prop :=
  Pt IsL b.slot.val n pl ∧ Pt IsL b.word.val 10 wp ∧ Pt IsL b.bit.val 6 bp ∧ IsL b.value v
/-- The same claim as a link of the model. -/
def PlanesIs (b : link.BitClaim) (n : ℕ) (l : Inner.Link L) : Prop :=
  ∃ wp bp, BitsIs b n l.pl wp bp l.val ∧ l.wt = fun bit i => eqv 10 wp i * eqv 6 bp bit
/-- A level of the product trees: nr coordinates of the row, and np of the position. -/
def LevelIs (v : link.tree.Level) (nr np : ℕ) (st : L × (ℕ → L)) : Prop :=
  Pt IsL v.row.val nr st.2 ∧ Pt IsL v.position.val np (drop nr st.2) ∧ IsL v.value st.1
/-- What the bottom of the trees leaves. -/
def BottomIs (b : link.tree.Bits × link.tree.Leaves) (nr w : ℕ) (o : Trees.BotOut L) : Prop :=
  Pt IsL b.1.row.val nr o.row ∧ Pt IsL b.1.word.val w o.word ∧ Pt IsL b.1.bit.val 6 o.bit ∧ IsL b.1.value o.value ∧
    Pt IsL b.2.weight.val 4 o.rb ∧ Pt IsL b.2.first.val (w + 4) o.tp ∧ Pt IsL b.2.second.val (w + 4) o.rt ∧ IsL b.2.value o.dv
/-- The claim on leaves, with d bases and a point of a coordinates. -/
def LeafIs (c : link.LeafClaim) (d a : ℕ) (two : Bool) (l : Linked L) : Prop :=
  GenIs c.generators d l.eta ∧ Pt IsL c.point.val a l.point ∧ IsL c.value l.value ∧
    match c.map with
    | none => two = false ∧ l.map = id
    | some mp => two = true ∧ IsMap mp l.map
/-- A sample, or a link on words, with points on n bits of a slot and w bits of a word. -/
def SampleIs (x : claims.Sample) (n w : ℕ) (pl wp : ℕ → L) (v : L) : Prop :=
  Pt IsL x.slot.val n pl ∧ Pt IsL x.word.val w wp ∧ IsL x.value v
/-- The claim that the zerocheck leaves. -/
def ClaimIs (c : claims.Claim) (n : ℕ) (o : (ℕ → L) × (ℕ → L) × L) : Prop :=
  Pt IsL c.slot.val n o.1 ∧ Pt IsL c.word.val 13 o.2.1 ∧ (∃ b, c.bits = .Eq b ∧ Pt IsL b.val 6 (drop 13 o.2.1)) ∧ IsL c.value o.2.2
/-- The crate holds the two tables. -/
def Files (X : Ext) : Prop := bytes X.terms.val = Tables.terms ∧ bytes X.constants.val = Tables.constants

end Refine.FlatRegistered.Code
