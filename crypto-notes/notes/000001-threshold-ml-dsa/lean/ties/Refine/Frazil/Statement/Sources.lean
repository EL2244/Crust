import Refine.Frazil.Statement.Forms
import Refine.Frazil.Statement.Keys
import Rust.Frazil.Funs.Sources
/-! # Positions, weights, spares and whole values

Sections 1 and 4 of specs/frazil.md, section 3 of specs/moulin-on-coverings.md, and the calls of sources.rs. -/
noncomputable section
namespace Refine.Frazil
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil Refine.SeedEngine Classical
open frazil.sources (Want Expanded)
open Refine.SeedEngine.Large (P room IsP pointP RedSix elsSix)

/-- o gives the weight φ_U of the holder of k in E at slot s, modulo q at the point -s, or modulo P at 0. -/
def WeighsE (k : seed_engine.keys.Keys) (s : ℕ) (o : sources.OverE) : Prop := ∀ U : U32, U.val < 2 ^ k.terms.n.val →
  sources.OverE.of o U ⦃ r => IsE (degreeOf k.terms) r (phi (pointE (degreeOf k.terms)) (slotE k.terms s) U.val k.me.val) ⦄
def WeighsQ (k : seed_engine.keys.Keys) (s : ℕ) (o : sources.OverQ) : Prop := ∀ U : U32, U.val < 2 ^ k.terms.n.val →
  sources.OverQ.of o U ⦃ r => IsQ r (phi pointQ (-(s : Fq)) U.val k.me.val) ⦄
def WeighsP (k : seed_engine.keys.Keys) (o : sources.OverP) : Prop := ∀ U : U32, U.val < 2 ^ k.terms.n.val →
  sources.OverP.of o U ⦃ r => IsP r (phi pointP 0 U.val k.me.val) ⦄
/-- Under 2^40 values, each at a block under 2^55. -/
def Placed (l : List Want) : Prop := l.length < 2 ^ 40 ∧ ∀ w ∈ l, w.block.val < 2 ^ 55
/-- x holds the points and the sums of the values a over K and b over the field of P^6 elements. -/
structure Source.Gave (σ : Source) (a b : List Want) (x : Expanded) : Prop where
  k : elsK x.k.val = a.map fun w => σ.pointK w.block.val w.slot.val w.owner.val
  ownK : elsK x.own_k.val = a.map fun w => σ.ownK w.block.val w.owner.val
  p : RedSix x.p.val ∧ elsSix x.p.val = b.map fun w => σ.pointSix w.block.val w.owner.val
  ownP : RedSix x.own_p.val ∧ elsSix x.own_p.val = b.map fun w => σ.ownSix w.block.val w.owner.val

/-- **Positions,** for numbers under 2^32, and the name of the streams. -/
def Positions : Prop := Words64 →
  (∀ rid : Array U8 64#usize, sources.name rid ⦃ r => bytes r.val = digest "frazil/pieces" (bytes rid.val) ⦄) ∧
  nats [sources.R, sources.R_COIN, sources.GAMMA, sources.LABELS, sources.LABEL_BLOCKS] = [320, 384, 448, 576, 26] ∧
  ∀ y i : Usize, y.val < 2 ^ 32 → i.val < 2 ^ 32 →
    sources.attempt y ⦃ r => r.val = attemptAt y.val ⦄ ∧ sources.kit y ⦃ r => r.val = kitAt y.val ⦄ ∧
    sources.coin y ⦃ r => r.val = coinAt y.val ⦄ ∧ sources.step i ⦃ r => r.val = stepAt i.val ⦄ ∧
    sources.seed y i ⦃ r => r.val = seedAt y.val i.val ⦄ ∧ sources.keeper_key y i ⦃ r => r.val = keeperKeyAt y.val i.val ⦄ ∧
    sources.keeper_blind y i ⦃ r => r.val = keeperBlindAt y.val i.val ⦄ ∧ sources.coin_key y i ⦃ r => r.val = coinKeyAt y.val i.val ⦄ ∧
    sources.verdicts y ⦃ r => r.val = verdictsAt y.val ⦄

/-- **Keys are seeded** on all sets, and on a family if they hold at most 2^22 seeds. On all sets and on a covering they have no set of
signers, so that both forms agree, and on a family for signers each held set comes with its set of signers in the family. form gives
this set, and new opens the streams. Seeded keys with sets of signers, which need not lie on a family, exist for the terms of a row with fixed signers. -/
def Signed : Prop := (∀ k, Fit k → Seeded k ∧ k.tag.signed.val = []) ∧
  (∀ F (σ : Source), FitOn F σ.keys → (σ.keys.sets.val.length ≤ 2 ^ 22 → Seeded σ.keys) ∧ if F.signers.val = 0 then σ.keys.tag.signed.val = []
    else ∀ a < σ.keys.sets.val.length, (σ.set a, σ.signed a) ∈ (nats F.sets.val).zip (nats F.signed.val)) ∧
  (∀ (σ : Source) (a : Usize) (U : U32), Seeded σ.keys → a.val < σ.keys.sets.val.length → U.val = σ.set a.val →
    sources.form σ.keys a U ⦃ r => r.val = σ.signed a.val ⦄) ∧
  (Words64 → ∀ k (nm : Array U8 64#usize), Seeded k → seed_engine.pieces.Pieces.new k nm ⦃ x => Opens x k (bytes nm.val) ⦄) ∧
  ∃ k p, Seeded k ∧ k.tag.signed.val ≠ [] ∧ Tabled p ∧ Serving p p.signers.val ∧ Serves k.terms p

/-- **Weights.** -/
def Weights : Prop := Words64 → ∀ k, Seeded k →
  (∀ s : Usize, s.val ≤ 32 → sources.OverQ.new k s ⦃ WeighsQ k s.val ⦄) ∧ sources.OverP.new k ⦃ WeighsP k ⦄ ∧
  ∀ s : Usize, s.val < k.terms.slots.val → sources.OverE.new k s ⦃ WeighsE k s.val ⦄

/-- **Spares.** Each word from the bound on gives way to its spare, for a bound from 2^63 on. -/
def Spares : Prop := ∀ (X : Ext) aes, Real X aes → ∀ k x nm, Seeded k → Opens x k nm → ∀ (a block : Usize) (words : Slice U64) (bound : U64),
  a.val < k.sets.val.length → block.val < 2 ^ 56 → words.val.length < 2 ^ 56 → 2 ^ 63 ≤ bound.val →
  sources.mend x a block words bound ⦃ r => nats r.val = (nats words.val).mapIdx fun i v =>
    if v < bound.val then v else spareUnder aes k.terms.long (pieceKey k nm a.val) (4 * block.val + 2 * i) bound.val ⦄

/-- **Whole values.** One pass over the seeds gives all points and sums. -/
def Expands : Prop := ∀ (X : Ext) aes, Real X aes → ∀ k (rid : Array U8 64#usize) (a b : Slice Want), Seeded k → Placed a.val → Placed b.val →
  (∀ w ∈ a.val, w.slot.val < k.terms.slots.val) →
  sources.expand k rid a b ⦃ (ofBatch aes k (bytes rid.val)).Gave a.val b.val ⦄ ∧
  ∀ without, sources.expand_under k rid a b without ⦃ (ofBatch aes k (bytes rid.val)).Gave a.val b.val ⦄

end Refine.Frazil
