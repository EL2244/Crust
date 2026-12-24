import Refine.SeedEngine.Statement.Long
import Refine.SeedEngine.Statement.Images
/-! # Slots and covers

The points, byte forms and covers of section 9 of specs/seed-engine.md. -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Rust seed_engine Finset _root_.SeedEngine
open Common (Bytes)
open Refine.Mldsa (read)

/-- Slot s modulo q. -/
def slotQ (s : ℕ) : Fq := -s
/-- I_s(z) for the κ slots a. -/
def indicator {R : Type} [CommRing R] (κ : ℕ) (a : ℕ → R) (s : ℕ) (z : R) : R :=
  ∏ t ∈ (range κ).erase s, (z - a t) * Ring.inverse (a s - a t)
/-- z_B at the point of holder j, for n holders with the points x and κ slots a. -/
def coverWord {R : Type} [CommRing R] (n κ : ℕ) (x a : ℕ → R) (B j : ℕ) : R :=
  (∏ s ∈ range κ, (x j - a s)) * ∏ l ∈ range n \ members B, (x j - x l)

/-- **These are the functions of the model.** The slots of valid terms have unit differences from each other and from all points, in E,
modulo q and modulo 2^n, and indicator and coverWord are Slots.basis and Slots.word. -/
def SlotsJoined : Prop := ∀ t : keys.Terms, Valid t →
  (∃ (π : Points (Fin t.n.val) K) (S : Slots π (Fin t.slots.val)), (∀ j, π.x j = pointE (degreeOf t) j) ∧ ∀ s, S.a s = slotE t s) ∧
  (∃ (π : Points (Fin t.n.val) Fq) (S : Slots π (Fin t.slots.val)), (∀ j, π.x j = pointQ j) ∧ ∀ s, S.a s = slotQ s) ∧
  (∀ n, 1 ≤ n → ∃ (π : Points (Fin t.n.val) (Lam n)) (S : Slots π (Fin t.slots.val)),
    (∀ j, π.x j = pointZ (degreeOf t) n j) ∧ ∀ s, S.a s = slotZ t n s) ∧
  ∀ (R : Type) [CommRing R] (π : Points (Fin t.n.val) R) (S : Slots π (Fin t.slots.val)) (x a : ℕ → R), (∀ j, π.x j = x j) →
    (∀ s, S.a s = a s) → (∀ (s : Fin t.slots.val) z, indicator t.slots.val a s z = S.basis s z) ∧
    ∀ B (j : Fin t.n.val), coverWord t.n.val t.slots.val x a B j = S.word univ (among t.n.val B) j

/-- Point i of m vectors of n bits, one for each coefficient, lowest first. n is a multiple of 8. -/
def planePoint (m n : ℕ) (b : Bytes) (i : ℕ) : K := ∑ c ∈ range m, (((number b).testBit (c * n + i)).toNat : K) * zeta m ^ c
/-- The bytes of points of E in this form. -/
def planeBytes (m : ℕ) (l : List K) : Bytes := (List.range m).flatMap fun c => pack 1 (l.map fun y => ((coords m y).testBit c).toNat)

/-- The cover of the holder of k at point i of a bundle of n points of bits, in round r after the digest g. -/
def coverBits (k : keys.Keys) (r : ℕ) (g : Bytes) (n i : ℕ) : K :=
  let m := degreeOf k.terms
  ∑ b ∈ range k.crews.val.length, planePoint m n (read (coverTape k b "seed-engine/cover-bits" r g) 0 (m * n / 8)) i *
    coverWord k.terms.n.val k.terms.slots.val (pointE m) (slotE k.terms) (nats k.crews.val)[b]! k.me.val
/-- The n values that BelowQ draws under the key for covers with number b, and the place after them. -/
def coverDraw (k : keys.Keys) (r : ℕ) (g : Bytes) (n b : ℕ) : Option (List ℕ × ℕ) :=
  manyBelowQ (coverTape k b "seed-engine/cover-residues" r g) n 0
/-- The cover at point i of a bundle of n residues. -/
def coverResidues (k : keys.Keys) (r : ℕ) (g : Bytes) (n i : ℕ) : Fq :=
  ∑ b ∈ range k.crews.val.length, ((((coverDraw k r g n b).elim [] (·.1)).getD i 0 : ℕ) : Fq) *
    coverWord k.terms.n.val k.terms.slots.val pointQ slotQ (nats k.crews.val)[b]! k.me.val
/-- Point i of m planes of c values of n bits, and the bytes of points in this form. -/
def ringPoint (m n c : ℕ) (b : Bytes) (i : ℕ) : Lam n := along (zetaL m n) m fun d => (split n (m * c) (number b))[d * c + i]!
def ringPlanes (m n : ℕ) (l : List (Lam n)) : Bytes := pack n ((List.range m).flatMap fun d => l.map fun y => (coordsZ m n y)[d]!)
/-- The cover at point i of a bundle of c points modulo 2^n, whose bytes start at byte a of each stream. -/
def coverRing (k : keys.Keys) (r : ℕ) (g : Bytes) (n c a i : ℕ) : Lam n :=
  let m := degreeOf k.terms
  ∑ b ∈ range k.crews.val.length, ringPoint m n c (read (coverTape k b "seed-engine/cover-ring" r g) a ((m * c * n + 7) / 8)) i *
    coverWord k.terms.n.val k.terms.slots.val (pointZ m n) (slotZ k.terms n) (nats k.crews.val)[b]! k.me.val
/-- Each stream for covers holds n strings under q in its first 2^56 bytes. -/
def CoversDraw (k : keys.Keys) (r : ℕ) (g : Bytes) (n : ℕ) : Prop :=
  ∀ b < k.crews.val.length, ∃ l, ∃ j ≤ 2 ^ 56, coverDraw k r g n b = some (l, j)

end Refine.SeedEngine.Batch
