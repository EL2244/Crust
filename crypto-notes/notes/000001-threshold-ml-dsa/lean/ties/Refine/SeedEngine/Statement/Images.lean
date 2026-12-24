import Refine.SeedEngine.Statement.Galois
/-! # Points modulo 2^n, read in the check ring

As E is read in K, the Galois ring is read as its image in the check ring, so a point modulo 2^n is an element of Lam n. -/
noncomputable section
namespace Refine.SeedEngine
open Aeneas Aeneas.Std Rust seed_engine

/-- The coefficients of y, as integers under 2^h, on the powers of z. At the x of a narrower check ring this is y modulo 2^n, at the x of K
it is y modulo 2, and at the x of a wider check ring it is a lift. -/
def readAt {R : Type} [CommRing R] {h : ℕ} (z : R) (y : Lam h) : R := along z 256 ((coordsL h y)[·]!)
/-- The point of holder j, and slot s. -/
def pointZ (m n j : ℕ) : Lam n := digits (zetaL m n) (j + 1)
def slotZ (t : keys.Terms) (n s : ℕ) : Lam n := if s = 0 then 0 else digits (zetaL (degreeOf t) n) (t.n.val + s)
/-- The m coordinates of a point, and pr, which takes coordinate 0. -/
def coordsZ (m n : ℕ) (y : Lam n) : List ℕ := coordsOn (zetaL m n) m n y
def prZ (m n : ℕ) (y : Lam n) : ℕ := (coordsZ m n y)[0]!
/-- The count points that some planes of count words hold. -/
def pointsZ (m n planes count : ℕ) (l : List U64) : List (Lam n) :=
  (List.range count).map fun i => along (zetaL m n) planes fun c => (nats l)[c * count + i]!
/-- c elements of the check ring from 256 coefficients each, and eight words as a point. -/
def wholeL (n c : ℕ) (l : List ℕ) : List (Lam n) := (List.range c).map fun i => along (genL n) 256 fun a => l[256 * i + a]!
def elZ (m n : ℕ) (a : Array U64 8#usize) : Lam n := along (zetaL m n) m ((nats a.val)[·]!)

/-- **These are the images.** Points, slots, coordinates and readings are those of the Galois ring under intoL, and readAt keeps sums and
products and the root of the modulus of E where it narrows. -/
def Images : Prop := ∀ m n, Degree m → 1 ≤ n →
  (∀ j, j + 1 < 2 ^ m → intoL m n (pointG m n j) = pointZ m n j) ∧ (∀ y, coordsZ m n (intoL m n y) = coordsG m n y) ∧
  (∀ t s, degreeOf t = m → intoL _ n (slotG t n s) = slotZ t n s) ∧ (∀ a, intoL m n (elG m n a) = elZ m n a) ∧
  (∀ count l, (pointsG m n count l).map (intoL m n) = pointsZ m n m count l) ∧ (∀ y : Lam n, Over y (readAt gen y)) ∧
  ∀ h, n ≤ h → readAt (genL n) (zetaL m h) = zetaL m n ∧ ∃ φ : Lam h →+* Lam n, ∀ y, φ y = readAt (genL n) y

end Refine.SeedEngine
