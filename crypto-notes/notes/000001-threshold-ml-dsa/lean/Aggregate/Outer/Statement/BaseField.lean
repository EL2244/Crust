import Aggregate.Outer.Proof.Fields.Irreducible
/-! # Irreducibility of the field moduli

This module proves that X^64 + X^4 + X^3 + X + 1 is irreducible over GF(2), builds the field K of section 1 of specs/aggregate-proof-system.md as `K64`, and
shows that it has 2^64 elements. It proves that Y^3 + Y + 1 is irreducible
over K, which gives a field of 2^192 elements. It
checks limb formulas for product, squaring, reduction and repeated squaring in the extension of K by Y^4 + Y^3 + (X +
1) Y + 1, and with them proves that this modulus is irreducible, so the extension is the field E_4 of the same
section. It also proves
that q = 8,380,417
is prime. -/

set_option exponentiation.threshold 400

open Polynomial

namespace Aggregate.Circuit

/-- The modulus x^64 + x^4 + x^3 + x + 1 of K as a natural number. Bit `i` holds the coefficient of x^i. -/
def fKn : ℕ := 0x1000000000000001b

theorem ev_fKn {R : Type*} [CommRing R] [CharP R 2] (x : R) :
    ev x fKn = x ^ 64 + x ^ 4 + x ^ 3 + x + 1 := by
  have : fKn = 2 ^ 64 ^^^ 2 ^ 4 ^^^ 2 ^ 3 ^^^ 2 ^^^ 1 := by decide +kernel
  rw [this]; simp only [ev_xor, ev_two_pow, ev_two, ev_one]

theorem k64_irreducible : Irreducible (X ^ 64 + X ^ 4 + X ^ 3 + X + 1 : (ZMod 2)[X]) := by
  refine irreducible_of_rabin _ 64 2 [32] (ZMod.card 2) (by compute_degree!) (by norm_num)
    (by decide +kernel) ?_
  intro L _ _ α hα
  haveI : CharP L 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) L).injective 2
  have hf : ev α fKn = 0 := by rw [ev_fKn]; simpa using hα
  refine ⟨frob_eq_of_cert α fKn 64 64 hf (by decide +kernel), ?_⟩
  intro m hm
  have : m = 32 := by simpa using hm
  subst this
  exact frob_ne_of_cert α fKn 64 32 6656922126492271877 6037868468195985863 hf
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The modulus X^64 + X^4 + X^3 + X + 1 of the field K, as a polynomial over GF(2). It is irreducible by
`k64_irreducible`. -/
noncomputable def fK : (ZMod 2)[X] := X ^ 64 + X ^ 4 + X ^ 3 + X + 1

theorem fK_irreducible : Irreducible fK := by unfold fK; exact k64_irreducible

instance : Fact (Irreducible fK) := ⟨fK_irreducible⟩

theorem fK_natDegree : fK.natDegree = 64 := by unfold fK; compute_degree!

theorem fK_ne_zero : fK ≠ 0 := fK_irreducible.ne_zero

/-- The field K = GF(2)[X]/(X^64 + X^4 + X^3 + X + 1) of section 1 of specs/aggregate-proof-system.md, built as the
adjunction of a root of `fK`. It is a field because `fK` is irreducible, and it has 2^64 elements. -/
abbrev K64 : Type := AdjoinRoot fK

/-- The class of X in `K64`, a root of `fK`. Bit i of a word of K is the coefficient of the i-th power of this element. -/
noncomputable def xK : K64 := AdjoinRoot.root fK

instance : CharP K64 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) K64).injective 2

instance : Module.Finite (ZMod 2) K64 := (AdjoinRoot.powerBasis fK_ne_zero).finite

instance : Finite K64 := Module.finite_of_finite (ZMod 2)

theorem finrank_K64 : Module.finrank (ZMod 2) K64 = 64 := by
  rw [(AdjoinRoot.powerBasis fK_ne_zero).finrank, AdjoinRoot.powerBasis_dim, fK_natDegree]

theorem card_K64 : Nat.card K64 = 2 ^ 64 := by
  rw [card_adjoinRoot fK fK_ne_zero, fK_natDegree, Nat.card_zmod]

theorem aeval_fK {R : Type*} [CommRing R] [Algebra (ZMod 2) R] (r : R) :
    aeval r fK = r ^ 64 + r ^ 4 + r ^ 3 + r + 1 := by simp [fK]

theorem ev_xK : ev xK fKn = 0 := by
  rw [ev_fKn]
  have h : aeval xK fK = 0 := by
    rw [xK, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  rwa [aeval_fK] at h

theorem e192_irreducible : Irreducible (X ^ 3 + X + 1 : K64[X]) := by
  letI : Fintype K64 := Fintype.ofFinite _
  refine irreducible_of_rabin _ 3 (2 ^ 64) [1] (by rw [← Nat.card_eq_fintype_card, card_K64])
    (by compute_degree!) (by norm_num) (by decide) ?_
  intro L _ _ α hα
  haveI : CharP L 2 := charP_of_injective_algebraMap (algebraMap K64 L).injective 2
  have hf : ev α 11 = 0 := by
    have : (11 : ℕ) = 2 ^ 3 ^^^ 2 ^^^ 1 := by decide
    rw [this]; simp only [ev_xor, ev_two_pow, ev_two, ev_one]; simpa using hα
  refine ⟨?_, ?_⟩
  · rw [← pow_mul]; exact frob_eq_of_cert α 11 3 192 hf (by decide +kernel)
  · intro m hm
    have : m = 1 := by simpa using hm
    subst this
    rw [pow_one]
    exact frob_ne_of_cert α 11 3 64 4 3 hf (by decide +kernel) (by decide) (by decide +kernel)

section Limbs

variable {R : Type*} [CommRing R] [CharP R 2]

/-- The value of the four limbs of `c` in the basis 1, `y`, `y`^2, `y`^3 of a commutative ring `R` of characteristic 2.
Each limb is a natural number, read as a polynomial over GF(2) and evaluated at `x`. In E_4, `x` is the class of x and
`y` is the root Y. -/
def ev4 (x y : R) (c : ℕ × ℕ × ℕ × ℕ) : R :=
  ev x c.1 + ev x c.2.1 * y + ev x c.2.2.1 * y ^ 2 + ev x c.2.2.2 * y ^ 3

/-- Reduces an element with the seven limbs `c0` to `c6` of Y^0 to Y^6 modulo Y^4 + Y^3 + (x + 1)Y + 1, and returns four
limbs. A product by x is a left shift of one bit. The limbs are not reduced modulo the modulus of K. -/
def fold4 (c0 c1 c2 c3 c4 c5 c6 : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let t := c5 ^^^ c6
  let u := c4 ^^^ c5 ^^^ c6
  (c0 ^^^ u, c1 ^^^ c4 ^^^ u <<< 1, c2 ^^^ c5 ^^^ t <<< 1, c3 ^^^ c4 ^^^ c5 ^^^ c6 <<< 1)

theorem ev4_fold4 (x y : R) (hy : y ^ 4 + y ^ 3 + (x + 1) * y + 1 = 0) (c0 c1 c2 c3 c4 c5 c6 : ℕ) :
    ev4 x y (fold4 c0 c1 c2 c3 c4 c5 c6) = ev x c0 + ev x c1 * y + ev x c2 * y ^ 2 +
      ev x c3 * y ^ 3 + ev x c4 * y ^ 4 + ev x c5 * y ^ 5 + ev x c6 * y ^ 6 := by
  simp only [ev4, fold4, ev_xor, ev_shiftLeft]
  generalize ev x c0 = C0, ev x c1 = C1, ev x c2 = C2, ev x c3 = C3, ev x c4 = C4, ev x c5 = C5,
    ev x c6 = C6
  grind

/-- The product of two elements of E_4 given by four limbs each. It takes nine carry-less products of limbs in a two-level
Karatsuba scheme, then applies `fold4`. The limbs of the result are not reduced modulo the modulus of K. -/
def prod4 (a b : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let p0 := clmul 64 a.1 b.1 0
  let p1 := clmul 64 a.2.1 b.2.1 0
  let p2 := clmul 64 a.2.2.1 b.2.2.1 0
  let p3 := clmul 64 a.2.2.2 b.2.2.2 0
  let l1 := clmul 64 (a.1 ^^^ a.2.1) (b.1 ^^^ b.2.1) 0 ^^^ p0 ^^^ p1
  let h1 := clmul 64 (a.2.2.1 ^^^ a.2.2.2) (b.2.2.1 ^^^ b.2.2.2) 0 ^^^ p2 ^^^ p3
  let m0 := clmul 64 (a.1 ^^^ a.2.2.1) (b.1 ^^^ b.2.2.1) 0
  let m2 := clmul 64 (a.2.1 ^^^ a.2.2.2) (b.2.1 ^^^ b.2.2.2) 0
  let m1 := clmul 64 (a.1 ^^^ a.2.1 ^^^ a.2.2.1 ^^^ a.2.2.2) (b.1 ^^^ b.2.1 ^^^ b.2.2.1 ^^^ b.2.2.2) 0
    ^^^ m0 ^^^ m2
  fold4 p0 l1 (p1 ^^^ m0 ^^^ p0 ^^^ p2) (m1 ^^^ l1 ^^^ h1) (m2 ^^^ p1 ^^^ p3 ^^^ p2) h1 p3

/-- States that each of the four limbs is below 2^64, so that it is one word. -/
def fits4 (b : ℕ × ℕ × ℕ × ℕ) : Prop :=
  b.1 < 2 ^ 64 ∧ b.2.1 < 2 ^ 64 ∧ b.2.2.1 < 2 ^ 64 ∧ b.2.2.2 < 2 ^ 64

instance (b : ℕ × ℕ × ℕ × ℕ) : Decidable (fits4 b) := by unfold fits4; infer_instance

theorem ev4_prod4 (x y : R) (hy : y ^ 4 + y ^ 3 + (x + 1) * y + 1 = 0) (a b : ℕ × ℕ × ℕ × ℕ)
    (hb : fits4 b) : ev4 x y (prod4 a b) = ev4 x y a * ev4 x y b := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨b0, b1, b2, b3⟩ := b
  obtain ⟨h0, h1, h2, h3⟩ := hb
  simp only at h0 h1 h2 h3
  rw [prod4, ev4_fold4 x y hy]
  simp only [ev4, ev_xor, ev_clmul x 64 _ _ _ h0, ev_clmul x 64 _ _ _ h1,
    ev_clmul x 64 _ _ _ h2, ev_clmul x 64 _ _ _ h3,
    ev_clmul x 64 _ _ _ (Nat.xor_lt_two_pow h0 h1), ev_clmul x 64 _ _ _ (Nat.xor_lt_two_pow h2 h3),
    ev_clmul x 64 _ _ _ (Nat.xor_lt_two_pow h0 h2), ev_clmul x 64 _ _ _ (Nat.xor_lt_two_pow h1 h3),
    ev_clmul x 64 _ _ _ (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow h0 h1) h2) h3),
    ev_zero]
  generalize ev x a0 = A0, ev x a1 = A1, ev x a2 = A2, ev x a3 = A3, ev x b0 = B0, ev x b1 = B1,
    ev x b2 = B2, ev x b3 = B3
  grind

/-- Reduces each of the four limbs modulo `fKn`. This keeps the value of each limb in K. -/
def red4 (c : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (redc fKn 64 64 c.1, redc fKn 64 64 c.2.1, redc fKn 64 64 c.2.2.1, redc fKn 64 64 c.2.2.2)

theorem ev4_red4 (x y : R) (hx : ev x fKn = 0) (c : ℕ × ℕ × ℕ × ℕ) :
    ev4 x y (red4 c) = ev4 x y c := by
  simp only [ev4, red4, ev_redc x fKn 64 hx]

/-- The square of an element of E_4. It squares each limb carry-lessly, places the squares at Y^0, Y^2, Y^4 and Y^6,
applies `fold4`, and reduces the limbs with `red4`. -/
def sqr4 (a : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  red4 (fold4 (clmul 64 a.1 a.1 0) 0 (clmul 64 a.2.1 a.2.1 0) 0 (clmul 64 a.2.2.1 a.2.2.1 0) 0
    (clmul 64 a.2.2.2 a.2.2.2 0))

theorem ev4_sqr4 (x y : R) (hx : ev x fKn = 0) (hy : y ^ 4 + y ^ 3 + (x + 1) * y + 1 = 0)
    (a : ℕ × ℕ × ℕ × ℕ) (ha : fits4 a) : ev4 x y (sqr4 a) = ev4 x y a ^ 2 := by
  obtain ⟨a0, a1, a2, a3⟩ := a
  obtain ⟨h0, h1, h2, h3⟩ := ha
  simp only at h0 h1 h2 h3
  rw [sqr4, ev4_red4 x y hx, ev4_fold4 x y hy]
  simp only [ev4, ev_clmul x 64 _ _ _ h0, ev_clmul x 64 _ _ _ h1,
    ev_clmul x 64 _ _ _ h2, ev_clmul x 64 _ _ _ h3, ev_zero]
  generalize ev x a0 = A0, ev x a1 = A1, ev x a2 = A2, ev x a3 = A3
  clear hx hy
  grind

/-- Applies `sqr4` `k` times, so that the result is the argument raised to 2^k. It returns none if a limb of an argument
to `sqr4` is 2^64 or more. -/
def frob4 : ℕ → ℕ × ℕ × ℕ × ℕ → Option (ℕ × ℕ × ℕ × ℕ)
  | 0, a => some a
  | k + 1, a => if fits4 a then frob4 k (sqr4 a) else none

theorem ev4_frob4 (x y : R) (hx : ev x fKn = 0) (hy : y ^ 4 + y ^ 3 + (x + 1) * y + 1 = 0) :
    ∀ (k : ℕ) (a r : ℕ × ℕ × ℕ × ℕ), frob4 k a = some r → ev4 x y r = ev4 x y a ^ (2 ^ k)
  | 0, a, r, h => by simp [frob4] at h; subst h; simp
  | k + 1, a, r, h => by
    rw [frob4] at h
    split_ifs at h with ha
    rw [ev4_frob4 x y hx hy k _ r h, ev4_sqr4 x y hx hy a ha, ← pow_mul, pow_succ']

end Limbs

/-- The limbs of Y^(2^128) in E_4, where Y is the root of Y^4 + Y^3 + (x + 1)Y + 1. -/
def r4 : ℕ × ℕ × ℕ × ℕ :=
  (6900460130365640762, 10767932417083435491, 6150514190456738320, 6924903131562368505)
/-- The limbs of the inverse of Y^(2^128) + Y in E_4. Its existence shows that Y^(2^128) differs from Y, so Y lies in no
subfield of 2^128 elements. -/
def u4 : ℕ × ℕ × ℕ × ℕ :=
  (11542259514132948491, 2313217113134980607, 11536589149989756402, 13835058055282163723)

theorem frob4_128 : frob4 128 (0, 1, 0, 0) = some r4 := by decide +kernel
theorem frob4_256 : frob4 128 r4 = some (0, 1, 0, 0) := by decide +kernel
theorem inv4 : red4 (prod4 (r4.1, r4.2.1 ^^^ 1, r4.2.2.1, r4.2.2.2) u4) = (1, 0, 0, 0) := by
  decide +kernel

theorem e256_irreducible : Irreducible (X ^ 4 + X ^ 3 + C (xK + 1) * X + 1 : K64[X]) := by
  letI : Fintype K64 := Fintype.ofFinite _
  refine irreducible_of_rabin _ 4 (2 ^ 64) [2] (by rw [← Nat.card_eq_fintype_card, card_K64])
    (by compute_degree!) (by norm_num) (by decide) ?_
  intro L _ _ α hα
  haveI : CharP L 2 := charP_of_injective_algebraMap (algebraMap K64 L).injective 2
  set x : L := algebraMap K64 L xK with hxdef
  have hx : ev x fKn = 0 := by rw [hxdef, ← ev_map, ev_xK, map_zero]
  have hy : α ^ 4 + α ^ 3 + (x + 1) * α + 1 = 0 := by simpa [hxdef] using hα
  have hY : ev4 x α (0, 1, 0, 0) = α := by simp [ev4]
  have e1 := ev4_frob4 x α hx hy 128 _ _ frob4_128
  have e2 := ev4_frob4 x α hx hy 128 _ _ frob4_256
  rw [hY] at e1 e2
  refine ⟨?_, ?_⟩
  · rw [← pow_mul, show 64 * 4 = 128 + 128 by norm_num, pow_add, pow_mul, ← e1, ← e2]
  · intro m hm
    have : m = 2 := by simpa using hm
    subst this
    rw [← pow_mul, show 64 * 2 = 128 by norm_num, ← e1]
    intro h
    have e3 := ev4_prod4 x α hy (r4.1, r4.2.1 ^^^ 1, r4.2.2.1, r4.2.2.2) u4 (by decide +kernel)
    rw [← ev4_red4 x α hx, inv4] at e3
    have e4 : ev4 x α (r4.1, r4.2.1 ^^^ 1, r4.2.2.1, r4.2.2.2) = ev4 x α r4 + α := by
      simp only [ev4, ev_xor, ev_one]; ring
    rw [e4, h, CharTwo.add_self_eq_zero, zero_mul] at e3
    simp [ev4] at e3

instance qPrime : Fact (Nat.Prime 8380417) := ⟨by norm_num⟩

end Aggregate.Circuit
