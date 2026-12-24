import Refine.OutsideTables.Statement.Values
import Rust.OutsideTables.Funs.Draw
/-! # The lock keys and the sources of a batch

Sections 2 and 4 of specs/outside-tables.md, the sentences on pieces. Sources, pieces and forms are those of Frazil. -/
noncomputable section
namespace Refine.OutsideTables
open Aeneas Aeneas.Std Aeneas.Std.WP Rust outside_tables Refine.SeedEngine Classical
open outside_tables.profile (Profile)
open outside_tables.order (Order)
open Common (Bytes)
open Refine.SeedEngine.Large (P Fp pointP)
open Refine.Frazil (Source Seeded Serves planes inSlot ringBits)
open _root_.MoulinTables.Two (near)

/-- Words have 64 bits, the calls on AES compute the cipher aes, and the hash functions of moulin-core are the standard ones. -/
abbrev Standard (X : Ext) (aes : Cipher) : Prop := Frazil.Real X.toFrazil aes

section
variable (σ : Source)
/-- The points in slot s of values modulo P from string number string on, and of elements of K from a block on. -/
def pointsAt (s string block : ℕ) : Vals :=
  (fun c => σ.form pointP (-(s : Fp)) 0 fun a => (σ.value P a (string + 2 * c) : ℕ),
    fun c => σ.form (pointE σ.deg) (slotE σ.keys.terms s) 0 (σ.pieceK (block + 2 * c)))
/-- λ and λ': four strings of eight bytes, and then two blocks. -/
def lockAt (s : ℕ) : Vals := pointsAt σ s 0 2
variable (p : Profile)
/-- The piece of r at coefficient i of attempt y, and the point of û before the reply. -/
def rAt (y i a : ℕ) : ℕ := σ.four a (256 * y + i)
def secondAt (y i : ℕ) : Fp := σ.form pointP (-((i % slots p : ℕ) : Fp)) 0 fun a => (near P (rAt σ y i a : ZMod (2 ^ ringBits p.inner 0)) : ℕ)
/-- The first block of kit y, its wires from r̂₀ on, and the form of the pieces of r̂₀ scaled to 2^22 on υ. -/
def kitAt (y : ℕ) : ℕ := 2 ^ 30 + 128 * y
def wiresAt (y : ℕ) : Vals := pointsAt σ (y % slots p) (4 * kitAt y + 2) (kitAt y + 3 + 4 * keepers p)
def turnAt (y : ℕ) : GR σ.deg 32 := σ.overG 32 (y % slots p) (σ.piece P (2 ^ 22) (4 * kitAt y + 2) (4 * kitAt y))
/-- d holds the points of all sources of a batch. Forms in the Galois ring are taken modulo 2^32, slot by slot. -/
structure Drew (o : Order) (d : draw.Drawn) : Prop where
  r : d.r.val.map (nats ·.val) = (List.range (slots p)).map fun s =>
    planes (256 * inSlot p.inner (count o 0) s) fun k => σ.overG 32 s (rAt σ (slots p * (k / 256) + s) (k % 256))
  u : d.u.val.length = count o 0 ∧ ∀ y, ∀ x ∈ d.u.val[y]?, Holds 256 x.val (secondAt σ p y)
  wires : d.wires.val.length = count o 1 ∧ ∀ y, ∀ x ∈ d.wires.val[y]?, Has (wireLens p) x (wiresAt σ p y)
  scaled : d.scaled.val.map (nats ·.val) = (List.range (slots p)).map fun s =>
    planes (count o 1 / slots p) fun i => turnAt σ p (slots p * i + s)
end
/-- The streams of the lock keys, and those of the batch rid. -/
def ofLocks (aes : Cipher) (k : seed_engine.keys.Keys) (kid : Bytes) : Source := ⟨aes, k, digest "frazil-outside/lock" kid⟩
def ofBatch (aes : Cipher) (k : seed_engine.keys.Keys) (rid : Bytes) : Source := ⟨aes, k, digest "frazil-outside/pieces" rid⟩

/-- **The draws,** on keys with one seed for each of at most 2^22 sets. -/
def Draws : Prop := ∀ (X : Ext) aes, Standard X aes → ∀ k, Seeded k →
  (∀ kid : Digest, draw.locks k kid ⦃ r => r.val.length = k.terms.slots.val ∧
    ∀ s, ∀ x ∈ r.val[s]?, Has (4, 1) x (lockAt (ofLocks aes k (bytes kid.val)) s) ⦄) ∧
  ∀ p o (rid : Digest) without, Row p → Serves k.terms p.inner → Fits p o →
    draw.batch k p o rid without ⦃ Drew (ofBatch aes k (bytes rid.val)) p o ⦄

end Refine.OutsideTables
