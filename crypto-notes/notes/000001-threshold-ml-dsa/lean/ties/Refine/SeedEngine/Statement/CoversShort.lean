import Refine.SeedEngine.Statement.Covers
import Refine.SeedEngine.Statement.ShortRing
/-! # Slots and covers modulo p

The third bundle of section 10 of specs/seed-engine.md. -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Rust seed_engine Finset _root_.SeedEngine
open Common (Bytes)

/-- Slot s modulo p. -/
def slotS (s : ℕ) : Fs := -s
/-- The n values that BelowP draws under the key for covers with number b, and the place after them. -/
def coverDrawS (k : keys.Keys) (r : ℕ) (g : Bytes) (n b : ℕ) : Option (List ℕ × ℕ) :=
  manyBelowP (coverTape k b "seed-engine/cover-short" r g) n 0
/-- The cover at point i of a bundle of n residues modulo p. -/
def coverShorts (k : keys.Keys) (r : ℕ) (g : Bytes) (n i : ℕ) : Fs :=
  ∑ b ∈ range k.crews.val.length, ((((coverDrawS k r g n b).elim [] (·.1)).getD i 0 : ℕ) : Fs) *
    coverWord k.terms.n.val k.terms.slots.val pointS slotS (nats k.crews.val)[b]! k.me.val
/-- Each stream for covers holds n strings under p in its first 2^56 bytes. -/
def CoversDrawS (k : keys.Keys) (r : ℕ) (g : Bytes) (n : ℕ) : Prop :=
  ∀ b < k.crews.val.length, ∃ l, ∃ j ≤ 2 ^ 56, coverDrawS k r g n b = some (l, j)
/-- The slots of valid terms have unit differences from each other and from all points modulo p. -/
def SlotsShort : Prop := ∀ t : keys.Terms, Valid t →
  ∃ (π : Points (Fin t.n.val) Fs) (S : Slots π (Fin t.slots.val)), (∀ j, π.x j = pointS j) ∧ ∀ s, S.a s = slotS s

end Refine.SeedEngine.Batch
