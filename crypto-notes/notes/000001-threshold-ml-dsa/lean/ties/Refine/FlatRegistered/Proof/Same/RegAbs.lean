-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.Abs
import Refine.FlatRegistered.Proof.Same.Digits
import Refine.Flat203.Proof.Registered
import Refine.FlatRegistered.Statement.Suite
import Rust.FlatVerifyRegistered.Types
/-! # What the values of the registered form stand for -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Aggregate.Iop Refine.Aggregate Refine.Flat aggregate_flat_verify_registered
open Refine.FlatRegistered.Listed (suite)
open Aggregate.Flat (cat eqR)
open Aggregate.Registered (Pub Mid OnEntries shownOf digestWords)
open Aggregate.Reader (wordsOf)
variable [X : Ext]

/-- The check passes exactly if p holds. -/
def Decides {α : Type} (r : core.result.Result α Refusal) (p : Prop) : Prop := match r with | .Ok _ => p | .Err _ => ¬ p

/-- The class has the sizes of P, and g is the nonce of the queries. -/
structure RegPinIs (pin : pins.registered.RegisteredPin) (P : Pub) (g : ℕ) : Prop where
  n : pin.base.n.val = P.n
  r : pin.base.row_bits.val = P.r
  top : pin.top.val = P.top
  tq : pin.queries.val = P.tq ∧ 1 ≤ P.tq ∧ P.tq ≤ 60
  nonce : pin.grind_queries.val = g ∧ 1 ≤ g ∧ g ≤ 56
  digest : DigestIs pin.base true P.rounded
  ok : P.Ok
/-- The statement holds the data P. -/
structure RegStIs (st : registered.statement.Statement) (P : Pub) (g : ℕ) : Prop where
  pin : RegPinIs st.pin P g
  indices : st.indices.val.map (·.val) = (List.range P.s).map P.index
  ct : st.ct.length = 8 * digestWords P.n P.rounded ∧ P.shown = shownOf P.n P.rounded (wordsOf (bytes st.ct.val))
/-- The shape of the trees. -/
def TreeIs (t : registered.link.Tree) (P : Pub) : Prop :=
  t.n.val = P.n ∧ t.r.val = P.r ∧ t.top.val = P.top ∧ t.slots.val = P.slots ∧ P.Ok

structure PlacesIs (x : registered.rounds.Places) (pl : Flat203.Reg.Places Fq Fp) : Prop where
  key : Pt IsF x.keys.val 7 pl.key
  mat : IsG x.matrices pl.mat
  batch : Pt IsF x.batch.val 7 pl.φ
  ring : Pt IsF x.ring.val 2 pl.ph
  digest : Pt IsG x.digest.val 6 pl.ph'
  claims : IsF x.ring_claim pl.cr ∧ IsG x.digest_claim pl.cr'
/-- The rows of tree 0 that the queries q open. -/
structure KeyRowsIs (x : registered.Opened) (tq : ℕ) (q : Flat203.Reg.Queried Fq Fp) : Prop where
  queries : x.queries.val.map (·.val) = q.xs ∧ q.xs.length = tq ∧ ∀ v ∈ q.xs, v < 8192 * 1023
  distinct : x.distinct.val.map (·.val) = Flat203.distinct q.xs
  rows : wds x.rows.val = q.rows ∧ q.rows.length = (Flat203.distinct q.xs).length * 136
  siblings : wds x.siblings.val = q.sibs
/-- The rounds on the folds, whose claims start at first. -/
structure FoldsIs (x : registered.rounds.Folds) (P : Pub) (first : Flat203.Reg.Queried Fq Fp → Fq × Fp)
    (f : Flat203.Reg.Folds Fq Fp) : Prop where
  opened : KeyRowsIs x.opened P.tq f.toQueried
  positions : x.positions.val.map (·.val) = f.xs
  ring : Pt IsF x.ring.val (P.n + 6) f.xz
  digest : Pt IsG x.digest.val (P.n + 6) f.yz
  steps : IsF x.ring_step f.γ ∧ IsG x.digest_step f.γ'
  claim : ∃ u v, IsF x.ring_claim.factor u ∧ IsF x.ring_claim.rest v ∧ f.claim = u * (first f.toQueried).1 + v
  claim' : ∃ u v, IsG x.digest_claim.factor u ∧ IsG x.digest_claim.rest v ∧ f.claim' = u * (first f.toQueried).2 + v
/-- The weights of entries and of records. -/
def WeightsIs (w : registered.rounds.Weights) (u : Aggregate.Registered.Out Fq Fp) : Prop :=
  IsF w.entries.1 u.be₀ ∧ IsG w.entries.2 u.be₀' ∧ IsF w.records.1 u.be₁ ∧ IsG w.records.2 u.be₁'
structure RegSidesIs (x : registered.rounds.Sides) (P : Pub) (o : Mid Fq Fp) (f : Flat203.Reg.Folds Fq Fp) : Prop where
  ring : Pt IsF x.ring_weights.val 13 o.weight
  digits : Pt IsG x.digit_weights.val (2 ^ (4 + P.cut.lc)) (eqR (4 + P.cut.lc) o.yg)
  weights : ∀ V, WeightsIs x.weights (Flat203.Reg.out P o f V)
  records : IsF x.records.1 (f.γ ^ (P.tq + 1) * o.cv) ∧ IsG x.records.2 (f.γ' ^ (P.tq + 1) * o.cv')

/-- A claim on the bits of 2^m entries. -/
def EntryIs (b : link.BitClaim) (m : ℕ) (x : OnEntries L) : Prop :=
  Pt IsL b.slot.val m x.entry ∧ Pt IsL b.word.val 3 x.word ∧ Pt IsL b.bit.val 6 x.bit ∧ IsL b.value x.val
/-- The tree of powers over 2^(e+1) places. -/
structure PowersIs (x : registered.powers.Rounds) (e : ℕ) (w : Flat203.Reg.Powers L) : Prop where
  ya : Pt IsL x.ya.val 23 w.ya
  batch : IsL x.batch w.lt
  place : Pt IsL x.place.val (e + 1) w.twisted.2
  base : Pt IsL x.base.val 5 (drop (e + 1) w.twisted.2)
  values : IsL x.twisted w.twisted.1 ∧ IsL x.value w.vb
  bits : Pt IsL x.bits.row.val (e + 1) w.bits.row ∧ Pt IsL x.bits.word.val 7 w.bits.word ∧ Pt IsL x.bits.bit.val 6 w.bits.bit ∧
    IsL x.bits.value w.bits.value
  leaves : Pt IsL x.leaves.1.val 13 w.leaves.2 ∧ IsL x.leaves.2 w.leaves.1
/-- The result of the trees. -/
structure RegLinkIs (x : registered.link.Link) (P : Pub) (f : Flat203.Reg.Folds Fq Fp) (l : Flat203.Reg.Grown L) : Prop where
  rows : IsF x.fold_rows.1 (Flat203.Reg.longF A P f l.V) ∧ IsG x.fold_rows.2 (Flat203.Reg.longG B P f l.V)
  bits : PlanesIs x.bits P.n (l.planes P.r (P.e - 4))
  entries : EntryIs x.entries (P.n + 6) (l.entries (P.e - 4))
  records : EntryIs x.records (P.n + 6) (l.records (P.e - 4))
  leaves : LeafIs x.leaves 14 (P.e + 12) true l.toLinked
  eta : Pt IsL x.leaves.generators.eta.val 14 l.eta
  powers : PowersIs x.powers P.e l.powers

end Refine.FlatRegistered.Code
