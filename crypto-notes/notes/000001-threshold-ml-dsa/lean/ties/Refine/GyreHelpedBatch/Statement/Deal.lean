import Refine.GyreHelpedBatch.Statement.Values
/-! # Dealing

A helper deals and takes as the model's `Deal` says, on streams that the oracle gives under its pair keys. `Deals` speaks of one
helper and of lists of words below `q` with the due lengths. The tests of length and range stand in `Statement/Engine`, and on a short
list `receive` panics. `OneTable` joins helpers whose pair keys agree, and no claim here says that they do. -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)

variable (O : Oracles) {g : Geometry}
/-- The streams to and from helper `me` in one phase of the batch `rid`, under its pair keys. A place is a use with a number. -/
def streams (me : Fin g.M) (key : Fin g.M → Bytes) (rid : Bytes) (phase : ℕ) : Deal.Streams g.M := fun i j x =>
  O.values (label "deal") [key (if i = me then j else i), rid, [.ofNat 256 phase, .ofNat 256 x.unpair.1], le 4 i, le 4 j] x.unpair.2
/-- The dealer keeps its own points of its dealings. -/
structure IsOwn (x : deal.Own) (c : Deal.Count) (st : Deal.Streams g.M) (me : Fin g.M) : Prop where
  randoms : Holds x.randoms.val ((List.range (Deal.dealings g c.random)).map fun u => (Deal.randomPoly g st me u).eval (helperPt me))
  covers : Holds x.covers.val ((List.range (Deal.dealings g c.cover)).map fun u => (Deal.coverPoly g st me u).eval (helperPt me))
/-- The count of values that dealer `i` sends helper `j`. -/
def sentCount (c : Deal.Count) (i j : Fin g.M) : ℕ := (Deal.sent g c 0 i j).length

/-- **Dealing and taking**, for at most `2^24` sharings of each kind. `deal` gives the padded points for each helper and keeps
its own. On any lists of the due lengths, `receive` gives the first random sharings and covers that the model extracts. -/
def Deals : Prop := Wide → ∀ (X : Streams) O, Draws X O → ∀ geo g, IsGeometry geo g →
  ∀ (me : Fin g.M) (i : Usize) (keys : Slice (Array U8 32#usize)) key (rid : Array U8 64#usize) (phase : U8) (nr nc dr dc : Usize),
    i.val = me → Strings keys.val (ofFn key) → nr.val ≤ 2 ^ 24 → nc.val ≤ 2 ^ 24 →
    let c : Deal.Count := ⟨nr, nc⟩
    let st := streams O me key (bytes rid.val) phase.val
    deal.dealings geo nr ⦃ r => r.val = Deal.dealings g nr ⦄ ∧
    (dr.val = Deal.dealings g nr → dc.val = Deal.dealings g nc →
      (∀ (a : Fin g.M) (a' : Usize), a'.val = a → deal.sent geo a' i dr dc ⦃ r => r.val = sentCount c a me ⦄) ∧
      deal.deal geo i keys rid phase dr dc ⦃ out own => Rows out.val (ofFn (Deal.sent g c st me)) ∧ IsOwn own c st me ⦄) ∧
    ∀ (incoming : Slice (alloc.vec.Vec U32)) got own, Rows incoming.val (ofFn got) → (∀ a, (got a).length = sentCount c a me) →
      IsOwn own c st me → deal.receive geo i keys rid phase incoming own (nr, nc) ⦃ r w =>
        Holds r.val ((List.range nr).map (Deal.tape g st got me)) ∧ Holds w.val ((List.range nc).map (Deal.covers g c st got me)) ⦄

/-- The input of a stream: the key, the batch, the phase with the use, the dealer and the receiver. -/
def streamInput (key rid : Bytes) (phase use i j : ℕ) : List Bytes := [key, rid, [.ofNat 256 phase, .ofNat 256 use], le 4 i, le 4 j]
/-- The streams of all helpers under the keys `K` of pairs. -/
def table (K : Fin g.M → Fin g.M → Bytes) (rid : Bytes) (phase : ℕ) : Deal.Streams g.M := fun i j x =>
  O.values (label "deal") (streamInput (K i j) rid phase x.unpair.1 i j) x.unpair.2
/-- **One table.** If both ends of each pair hold one key, and all name one batch and phase, each helper sends and takes as the model's helper does on one table. The input
of a stream fixes its key, batch, phase, use, dealer and receiver. -/
def OneTable : Prop :=
  (∀ O (g : Geometry) (K : Fin g.M → Fin g.M → Bytes) rid phase, (∀ i j, K i j = K j i) → ∀ c me got,
    let own := streams O me (K me) rid phase
    Deal.sent g c own me = Deal.sent g c (table O K rid phase) me ∧ Deal.tape g own got me = Deal.tape g (table O K rid phase) got me ∧
      Deal.covers g c own got me = Deal.covers g c (table O K rid phase) got me) ∧
  ∀ k k' r r' p p' u u' i i' j j', (∀ n ∈ [p, p', u, u'], n < 256) → (∀ n ∈ [i, i', j, j'], n < 2 ^ 32) →
    streamInput k r p u i j = streamInput k' r' p' u' i' j' → k = k' ∧ r = r' ∧ [p, u, i, j] = [p', u', i', j']
end Refine.GyreHelpedBatch
