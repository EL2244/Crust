import Refine.FrazilLarge.Statement.Commit
import Rust.FrazilLarge.Funs.Stock
/-! # Attempts, kits, loads and the stock

Sections 3, 6 and 7 of specs/frazil-large.md. The stock is the list of held batches. An item that is spent or lent to a list leaves
an empty place. -/
noncomputable section
namespace Refine.FrazilLarge
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.items (Order Nonces Kits)
open frazil_large.stock (Attempt Kit Load Held)
open Common (Bytes)

/-! ## Items -/
/-- The point in K of whole value number w, on 32 wires over bits. -/
def wholeAt (g : Grid) (w : ℕ) : K := ∑ c ∈ Finset.range 8, zeta 8 ^ c * ∑ k ∈ Finset.range 32, (g.val c (32 * w + k) : K) * gen ^ k
/-- Attempt a of a batch with these sets, before its commitment, and its coin. -/
structure IsAttempt (p : Profile) (x : Nonces) (sets a : ℕ) (y : Attempt) : Prop where
  u : nats y.u.val = (List.range 512).map fun i =>
    ((seen .Small x.u).val (i / 64) (64 * (sets * (a % valuesOf p) + a / valuesOf p) + i % 64)).toNat
  mu : y.mu.val = (x.mu.data.val.drop (bundles p * a)).take (bundles p)
  blinds : elsK y.blinds.val = (List.range p.t.val).map fun l => wholeAt (seen .Bit x.whole) ((p.t.val + 1) * a + l + 1)
  rest : y.w.val = [] ∧ bytes y.d.val = zeros 64
def coinOf (p : Profile) (x : Nonces) (a : ℕ) : K := wholeAt (seen .Bit x.whole) ((p.t.val + 1) * a)
/-- Verdict bit j on plane c, and its point in K. -/
def kitBit (y : Kit) (c j : ℕ) : ℕ := lane .Bit y.bits.val (128 * c + j)
def verdict (y : Kit) (j : ℕ) : K := ∑ c ∈ Finset.range 8, zeta 8 ^ c * kitBit y c j
/-- Kit number i of a batch with these sets. -/
structure IsKit (p : Profile) (x : Kits) (sets i : ℕ) (y : Kit) : Prop where
  lane : y.lane.val = i % valuesOf p % 4
  rho : pointIn y.rho = (seen .Wide x.rho).point .Wide 0 (i % valuesOf p / 4 * sets + i / valuesOf p)
  cover : pointIn y.cover = (seen .Wide x.cover).point .Wide 0 i
  bits : ∀ c < 8, ∀ j < 128, (kitBit y c j : ℤ) = (seen .Bit x.bits).val c (128 * (sets * (i % valuesOf p) + i / valuesOf p) + j)
/-- For each run of bundles, minus and then plus their points. -/
def Laid (each : ℕ) (x v : List U32) : Prop := v.length = 2560 ∧ ∀ i < 1280, let n := 2 * each * (i / each) + i % each
  IsQ v[n]! (-res x[i]!) ∧ IsQ v[n + each]! (res x[i]!)

/-! ## Shapes -/
/-- An attempt under the key k. Its commitment is empty until it is taken. -/
structure FitAttempt (k : Profile) (y : Attempt) : Prop where
  u : y.u.val.length = 512
  mu : ∃ s ≤ 4, Sized (1280 / 2 ^ s) q y.mu.val
  blinds : y.blinds.val.length = k.t.val
  w : y.w.val = [] ∨ Sized 1536 (2 ^ 14) y.w.val
structure FitLoad (k : Profile) (x : Load) : Prop where
  part : Part k x.profile
  ring : Shaped .Small x.ring 8 2816
  turns : Sized 2560 q x.turns.val.val
structure FitHeld (k : Profile) (h : Held) : Prop where
  sizes : h.attempts.val.length ≤ 144 ∧ h.coins.val.length = h.attempts.val.length ∧ h.kits.val.length ≤ 576 ∧
    (h.attempts.val = [] ∨ h.kits.val = [])
  attempts : ∀ y, some y ∈ h.attempts.val → FitAttempt k y
  kits : ∀ y, some y ∈ h.kits.val → y.lane.val < 4

/-! ## The stock -/
def counts (h : Held) : List ℕ := [h.attempts.val.countP (·.isSome), h.kits.val.countP (·.isSome)]
abbrev Store := List Held
/-- The first batch whose last digest begins with these bytes. -/
def Store.batch (m : Store) (first : Bytes) : Option ℕ := m.findIdx? fun h => first <+: bytes h.digest.val
/-- Drops the batches that hold no attempt and no kit, but for those with these digests. -/
def Store.sweep (m : Store) (lent : List Bytes) : Store := m.filter fun h => counts h ≠ [0, 0] ∨ bytes h.digest.val ∈ lent

/-! ## Claims -/
/-- **Items** from the points of a batch. The readings fix all words. -/
def Items : Prop := Words64 → (∀ k p o, Listed k → Part k p → Bounded o → ∀ sets i : Usize, sets.val = setsOf p o → i.val < o.count.val →
    (∀ x, Attempts o → FitNonces p o x → Attempt.of p x sets i ⦃ y κ => IsAttempt p x sets.val i.val y ∧ bytes y.load.val = zeros 64 ∧
      elK κ.val = coinOf p x i.val ∧ FitAttempt k y ⦄) ∧
    ∀ x, FitKits p o x → Kit.of p x sets i ⦃ IsKit p x sets.val i.val ⦄) ∧
  (∀ p x sets i y y', IsAttempt p x sets i y → IsAttempt p x sets i y' → y.load = y'.load → y = y') ∧
  (∀ p x sets i y y', IsKit p x sets i y → IsKit p x sets i y' → y = y') ∧
  (∀ y (j : Usize), j.val < 128 → Kit.bit y j ⦃ r => elK r = verdict y j.val ⦄) ∧
  ∀ d p ring x, Seated p → Shaped .Q x 1 1280 → Load.new d p ring x ⦃ r => r.digest = d ∧ r.profile = p ∧ r.ring = ring ∧
    Laid (256 / turnsOf p) x.data.val r.turns.val.val ∧ Sized 2560 q r.turns.val.val ⦄

/-- **The calls on the stock,** on all memory. -/
def Stocks : Prop := stock.Stock.Insts.CoreDefaultDefault.default ⦃ s => s.val = [] ⦄ ∧
  (∀ (d : Digest) (first : Slice U8), first.val.length ≤ 64 → stock.begins d first ⦃ r => (r = true ↔ bytes first.val <+: bytes d.val) ⦄) ∧
  ∀ s : stock.Stock, let m : Store := s.val
  (∀ first : Slice U8, first.val.length ≤ 64 → stock.Stock.batch s first ⦃ r => r.map (·.val) = m.batch (bytes first.val) ⦄) ∧
  (∀ b : Usize, ∀ h ∈ m[b.val]?, stock.Stock.count s b ⦃ r => nats r.val = counts h ⦄) ∧
  ∀ lent : Slice Digest, stock.Stock.sweep s lent ⦃ r => r.val = m.sweep (lent.val.map (bytes ·.val)) ⦄

end Refine.FrazilLarge
