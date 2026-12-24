import Refine.SeedEngine.Statement.Keys
/-! # The Galois ring over E and its check ring

Section 1 of specs/serac.md, on values modulo 2^n. The code computes modulo 2^64 or 2^32, and a claim for the width n reads
the low n bits of each word. -/
noncomputable section
namespace Refine.SeedEngine
open Aeneas Aeneas.Std Rust seed_engine Finset Polynomial Classical _root_.SeedEngine

/-- Values modulo 2^n. -/
abbrev Zn (n : ℕ) := ZMod (2 ^ n)
/-- The modulus of E at z, read over the integers. -/
def modulusE {R : Type} [CommRing R] (m : ℕ) (z : R) : R := z ^ m + digits z (lowTerms m)
/-- The modulus of K at x, read over the integers. -/
def modulusK {R : Type} [CommRing R] (x : R) : R := x ^ 256 + x ^ 10 + x ^ 5 + x ^ 2 + 1
/-- The Galois ring of degree m modulo 2^n, and the check ring modulo 2^n. -/
abbrev GR (m n : ℕ) := AdjoinRoot (modulusE m X : (Zn n)[X])
abbrev Lam (n : ℕ) := AdjoinRoot (modulusK X : (Zn n)[X])
/-- The elements z and x. -/
def genG (m n : ℕ) : GR m n := AdjoinRoot.root _
def genL (n : ℕ) : Lam n := AdjoinRoot.root _
/-- The sum of f i z^i over i under d. -/
def along {R : Type} [CommRing R] (z : R) (d : ℕ) (f : ℕ → ℕ) : R := ∑ i ∈ range d, (f i : R) * z ^ i
/-- The d coordinates of y on the powers of z, each under 2^n. -/
def coordsOn {R : Type} [CommRing R] (z : R) (d n : ℕ) (y : R) : List ℕ :=
  epsilon fun l => l.length = d ∧ (∀ x ∈ l, x < 2 ^ n) ∧ along z d (l[·]!) = y
def coordsG (m n : ℕ) (y : GR m n) : List ℕ := coordsOn (genG m n) m n y
def coordsL (n : ℕ) (y : Lam n) : List ℕ := coordsOn (genL n) 256 n y
/-- pr takes coordinate 0. -/
def prG (m n : ℕ) (y : GR m n) : ℕ := (coordsG m n y)[0]!

/-- The element with the bits of a as coordinates, the point of holder j, slot s, and the nodes of the check. -/
def inG (m n a : ℕ) : GR m n := digits (genG m n) a
def pointG (m n j : ℕ) : GR m n := inG m n (j + 1)
def slotG (t : keys.Terms) (n s : ℕ) : GR (degreeOf t) n := if s = 0 then 0 else inG _ n (t.n.val + s)
def nodeL (n i : ℕ) : Lam n := digits (genL n) i
/-- y is x modulo 2. -/
def Over {n : ℕ} (y : Lam n) (x : K) : Prop := ∃ p : ℤ[X], aeval (genL n) p = y ∧ aeval gen p = x
def OverE {m n : ℕ} (y : GR m n) (x : K) : Prop := ∃ p : ℤ[X], aeval (genG m n) p = y ∧ aeval (zeta m) p = x
/-- The root of the modulus of E that lies over the image of z in K. -/
def zetaL (m n : ℕ) : Lam n := epsilon fun y => modulusE m y = 0 ∧ Over y (zeta m)
/-- The image of an element of the Galois ring in the check ring. -/
def intoL (m n : ℕ) (y : GR m n) : Lam n := along (zetaL m n) m ((coordsG m n y)[·]!)
/-- Coefficient i of the sum over l under p of x_l(X) s_l(1 / X) modulo X^256 + 1, for run number g of x. -/
def starAt {R : Type} [CommRing R] (p : ℕ) (x s : ℕ → R) (g i : ℕ) : R := ∑ l ∈ range p, ∑ b ∈ range 256,
  (if b + i < 256 then 1 else -1) * x (256 * (p * g + l) + (b + i) % 256) * s (256 * l + b)
/-- The even root of X^2 + X = θ. -/
def evenRoot (n : ℕ) (θ : Zn n) : Zn n := epsilon fun x => 2 ∣ x ∧ x ^ 2 + x = θ

/-! ## Readings -/
/-- All words lie under 2^n. -/
def Under (n : ℕ) (l : List U64) : Prop := ∀ x ∈ l, x.val < 2 ^ n
/-- Eight words as an element of the Galois ring. The first m count. -/
def elG (m n : ℕ) (a : Array U64 8#usize) : GR m n := along (genG m n) m ((nats a.val)[·]!)
/-- The words r are the element y at the full width, with zeros from coordinate m on. -/
def IsG (m : ℕ) (r : Array U64 8#usize) (y : (n : ℕ) → GR m n) : Prop :=
  (∀ c, m ≤ c → (nats r.val)[c]! = 0) ∧ ∀ n ≤ 64, elG m n r = y n
/-- The point in lane i of m planes with count words each. -/
def laneG (m n count : ℕ) (l : List U64) (i : ℕ) : GR m n := along (genG m n) m fun c => (nats l)[c * count + i]!
/-- The count points of m planes. -/
def pointsG (m n count : ℕ) (l : List U64) : List (GR m n) := (List.range count).map (laneG m n count l)
/-- 256 words as an element of the check ring. -/
def elL (n : ℕ) (a : Array U64 256#usize) : Lam n := along (genL n) 256 ((nats a.val)[·]!)
/-- The words r are the element y. -/
def IsL (n : ℕ) (r : Array U64 256#usize) (y : Lam n) : Prop := Under n r.val ∧ elL n r = y

/-- **The rings are those of specs/serac.md.** For n from 1 on, coordinates are unique, an element is a unit exactly if it is not zero modulo 2,
and the image of the Galois ring in the check ring keeps sums and products and is one to one. Holders and slots have unit differences,
and so have the nodes. Each even value has one even root. -/
def Galois : Prop := ∀ n, 1 ≤ n →
  (∀ l : List ℕ, l.length = 256 → (∀ x ∈ l, x < 2 ^ n) → coordsL n (along (genL n) 256 (l[·]!)) = l) ∧
  (∀ y, along (genL n) 256 ((coordsL n y)[·]!) = y) ∧
  (∀ y : Lam n, ∃! x, Over y x) ∧ (∀ (y : Lam n) x, Over y x → (IsUnit y ↔ x ≠ 0)) ∧ Nodes (nodeL n) ∧
  (∀ θ : Zn n, 2 ∣ θ → ∃! x, 2 ∣ x ∧ x ^ 2 + x = θ) ∧ ∀ m, Degree m →
  (∀ l : List ℕ, l.length = m → (∀ x ∈ l, x < 2 ^ n) → coordsG m n (along (genG m n) m (l[·]!)) = l) ∧
  (∀ y, along (genG m n) m ((coordsG m n y)[·]!) = y) ∧
  (∀ y : GR m n, ∃! x, OverE y x) ∧ (∀ (y : GR m n) x, OverE y x → (IsUnit y ↔ x ≠ 0)) ∧
  (∀ a < 2 ^ m, ∀ b < 2 ^ m, a ≠ b → IsUnit (inG m n a - inG m n b)) ∧
  (∃! y : Lam n, modulusE m y = 0 ∧ Over y (zeta m)) ∧
  ∃ φ : GR m n →+* Lam n, Function.Injective φ ∧ ∀ y, φ y = intoL m n y

end Refine.SeedEngine
