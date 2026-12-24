import Refine.Frazil.Statement.Forms
import Refine.Frazil.Statement.Families
import Refine.Frazil.Statement.Items
import Refine.Frazil.Statement.View
import Rust.Frazil.Funs.Draw
/-! # The sources that a party draws for a batch

Section 4 of specs/frazil.md, the paragraph on pieces. Scaled pieces and roundings are those of the model. By section 3 of
specs/moulin-on-coverings.md, r and ϱ in the ring and γ modulo P take the wide form, and all other sources the signers' form. -/
noncomputable section
namespace Refine.Frazil
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.items (Order)
open _root_.MoulinTables.Two (scaled near)
open Refine.SeedEngine.Large (P room)

/-- The first n residues as numbers, and count points of the Galois ring as planes of coordinates. -/
def residues {m : ℕ} (n : ℕ) (x : ℕ → ZMod m) : List ℕ := (List.range n).map fun i => (x i).val
def planes {m n : ℕ} (count : ℕ) (x : ℕ → GR m n) : List ℕ :=
  (List.range m).flatMap fun c => (List.range count).map fun i => (coordsG m n (x i))[c]!

/-! ## Sources -/
/-- The string of μ at place i of attempt y. The strings lie lane by lane. -/
def muString (p : Profile) (y i : ℕ) : ℕ :=
  4 * attemptAt y + ∑ s ∈ Finset.range (i % lanes p), ceilDiv (1280 - s) (lanes p) + i / lanes p
/-- The first block of the label of the garbler of rank g. -/
def labelAt (y g : ℕ) : ℕ := attemptAt y + 576 + 26 * g

namespace Source
variable (σ : Source) (p : Profile)
/-- μ at the point 0, and its part of bundle t of the response. -/
def mask (y i : ℕ) : Fq := σ.signersQ 0 (σ.residue · (muString p y i))
def packed (y t : ℕ) : Fq := ∑ s ∈ Finset.range (lanes p) with lanes p * t + s < 1280,
  laneWeight p s σ.me * σ.signersQ (s + 1) (σ.residue · (muString p y (lanes p * t + s)))
/-- The piece of r and its coin. -/
def r (y i a : ℕ) : ℕ := σ.four a (4 * (attemptAt y + 320) + i)
def toss (y i a : ℕ) : ℕ := σ.four a (4 * (attemptAt y + 384) + i)
/-- The second form of r: rounded in three rounds, and scaled on its coin in two. -/
def second (y i : ℕ) : ZMod (m₀ p) := σ.signersM (m₀ p) 0 fun a =>
  if Three p then near P (σ.r y i a : ZMod (2 ^ ringBits p 0))
  else scaled (M₀ p) ((σ.r y i a, σ.toss y i a) : ZMod (2 ^ ringBits p 0) × ZMod (2 ^ ringBits p 0))
/-- The value modulo m at string s, scaled to M on the coin at string s'. -/
def piece (m M s s' a : ℕ) : ℕ := scaled M ((σ.value m a s, σ.value m a s') : ZMod m × ZMod m)
/-- γ and its scaled form. -/
def gamma (y i : ℕ) : ZMod P := σ.overM P 0 (σ.value P · (4 * (attemptAt y + 448) + 2 * i))
def gammaScaled (y i : ℕ) : ZMod (M₀ p) :=
  σ.signersM (M₀ p) 0 (σ.piece P (M₀ p) (4 * (attemptAt y + 448) + 2 * i) (4 * (attemptAt y + 512) + 2 * i))
/-- Place c of the label of an owner at this block, and its value at the holder itself. -/
def label (block owner c : ℕ) : ZMod (M₀ p) := σ.signersM (M₀ p) (2 ^ owner) (σ.value (M₀ p) · (4 * block + 2 * c))
def ownLabel (block c : ℕ) : ZMod (M₀ p) := σ.total (2 ^ σ.me) fun a => σ.value (M₀ p) a (4 * block + 2 * c)
/-- The mask of kit y, and the form of its pieces scaled to 2^22. -/
def kitMask (y : ℕ) : ZMod (m₀ p) := σ.signersM (m₀ p) 0 (σ.value (m₀ p) · (4 * kitAt y))
def kitTurn (y : ℕ) : GR σ.deg 32 := σ.overG 32 (y % p.slots.val) (σ.piece (m₀ p) (2 ^ 22) (4 * kitAt y) (4 * kitAt y + 2))

/-- x holds the points of attempt y, for the set U of f + 1 garblers. -/
structure DrewFor (U f y : ℕ) (x : draw.OfAttempt) : Prop where
  mask : nats x.mask.val = residues 1280 (σ.mask p y)
  packed : nats x.packed.val = residues (bundles p) (σ.packed p y)
  u : nats x.u.val = residues 256 (σ.second p y)
  gamma : nats x.gamma.val = residues (ifTwo p 128) (σ.gamma y)
  scaled : nats x.scaled.val = residues (ifTwo p 128) (σ.gammaScaled p y)
  labels : nats x.labels.val = residues (ifTwo p (52 * (f + 1))) fun k => σ.label p (labelAt y (k / 52)) (rising U)[k / 52]! (k % 52)
  own : nats x.own.val = residues (if U.testBit σ.me then ifTwo p 52 else 0) (σ.ownLabel p (labelAt y ((rising U).idxOf σ.me)))
/-- The same under the turn τ, on a row on which any T holders sign. -/
abbrev DrewAttempt (τ y : ℕ) (x : draw.OfAttempt) : Prop := σ.DrewFor p (garblers p τ y) p.f.val y x
/-- d holds the points of all these sources of a batch, for the garblers U y of attempt y. Forms in the Galois ring are taken modulo
2^32, slot by slot. -/
structure DrewBy (U : ℕ → ℕ) (f : ℕ) (o : Order) (d : draw.Drawn) : Prop where
  attempts : d.attempts.val.length = o.attempts.val ∧ ∀ y (h : y < d.attempts.val.length), σ.DrewFor p (U y) f y d.attempts.val[y]
  r : d.r.val.map (nats ·.val) = (List.range p.slots.val).map fun s =>
    planes (256 * inSlot p o.attempts.val s) fun k => σ.overG 32 s (σ.r (p.slots.val * (k / 256) + s) (k % 256))
  masks : nats d.masks.val = residues (madeKits p o) (σ.kitMask p)
  scaled : d.scaled.val.map (nats ·.val) = (List.range p.slots.val).map fun s =>
    planes (inSlot p (madeKits p o) s) fun i => σ.kitTurn p (p.slots.val * i + s)
  steps : nats d.steps.val = residues (ifTwo p (52 * p.n.val)) fun k => σ.label p (stepAt (k / 52)) (k / 52) (k % 52)
  ownStep : nats d.own_step.val = residues (ifTwo p 52) (σ.ownLabel p (stepAt σ.me))
abbrev Drew (o : Order) (d : draw.Drawn) : Prop := σ.DrewBy p (garblers p o.turn.val) p.f.val o d
end Source

/-! ## Readings -/
/-- x holds the modulus m with its constants. -/
structure IsModulus (x : draw.Modulus) (m : ℕ) : Prop where
  range : 2 ^ 26 ≤ m ∧ m < 2 ^ 49
  value : x.m.val = m
  bound : x.room.val = room m
  shift : x.shift.val = Nat.log 2 m
  inverse : x.«over».val = 2 ^ (63 + Nat.log 2 m) / m
/-- w gives the weight φ_U of the holder of k in a slot, at each width up to 32. -/
def WeighsG (k : seed_engine.keys.Keys) (slot : ℕ) (w : draw.OverRing) : Prop := ∀ U : U32, U.val < 2 ^ k.terms.n.val →
  let m := degreeOf k.terms
  draw.OverRing.of w U ⦃ x => (∀ c, m ≤ c → (nats x.val)[c]! = 0) ∧
    ∀ n ≤ 32, along (genG m n) m ((nats x.val)[·]!) = phi (pointG m n) (slotG k.terms n slot) U.val k.me.val ⦄

/-! ## Claims -/
/-- **Moduli from 2^26 to 2^49.** -/
def Moduli : Prop := Words64 →
  (∀ m : U64, 2 ^ 26 ≤ m.val → m.val < 2 ^ 49 → draw.Modulus.new m ⦃ x => IsModulus x m.val ⦄) ∧ ∀ x m, IsModulus x m →
    (∀ y : U128, (y.val < 2 ^ 78 → draw.Modulus.divide x y ⦃ a b => a.val = y.val / m ∧ b.val = y.val % m ⦄) ∧
      (y.val < 2 ^ 120 → draw.Modulus.reduce x y ⦃ r => r.val = y.val % m ⦄)) ∧
    ∀ a b : U64, (a.val < m → b.val < m → draw.Modulus.add x a b ⦃ r => r.val = (a.val + b.val) % m ⦄) ∧
      (0 < b.val → draw.Modulus.scaled x a b ⦃ r => r.val = (2 * m * a.val + b.val) / (2 * b.val) % m ⦄)

/-- **Weights in the Galois ring.** -/
def RingWeights : Prop := Words64 → ∀ k, Seeded k → ∀ slot : Usize, slot.val < k.terms.slots.val →
  draw.OverRing.new k slot ⦃ WeighsG k slot.val ⦄

/-- **The draw** gives the points of all these sources, on the rows on which any T holders sign. -/
def Draws : Prop := ∀ (X : Ext) aes, Real X aes → ∀ k p o (rid : Digest) without, Seeded k → Loose p → Serves k.terms p → Admits p o →
  draw.batch k p o rid without ⦃ (ofBatch aes k (bytes rid.val)).Drew p o ⦄

/-- **The draw with fixed signers** takes its garblers among them. The claim holds on any seeded keys, and it does not say which keys a
caller hands in. -/
def DrawsSigned : Prop := ∀ (X : Ext) aes, Real X aes → ∀ k p o (rid : Digest) without, Seeded k → Tabled p → Serving p p.signers.val →
  Serves k.terms p → Admits p o →
  draw.batch k p o rid without ⦃ (ofBatch aes k (bytes rid.val)).DrewBy p (signedGarblers p o.turn.val) p.cheaters.val o ⦄

/-- **These are the maps of the model in three rounds,** and a public value a under b is scaled to its nearest integer. -/
def Scalings : Prop := (∀ v : MoulinTables.Short, near P v = MoulinTables.up v) ∧
  (∀ e : MoulinTables.Dial, near P e = MoulinTables.widened e) ∧
  (∀ x : MoulinTables.Fp × MoulinTables.Fp, scaled (2 ^ 22) x = MoulinTables.scaled x) ∧
  ∀ m a b : ℕ, a < b → near m (a : ZMod b) = (2 * m * a + b) / (2 * b)

end Refine.Frazil
