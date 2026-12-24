import Aggregate.Outer.Statement.BaseField
import Aggregate.Outer.Statement.Layout
/-! # The fields of words and the points of the rows

This module defines the field `K` of 64-bit words, the fields `E2` and `E4` of two and four limbs over it, the
embedding `iota` of `E2` in `E4`, and the map `lam`. It also defines the Cantor basis `cb` and the row points `cm` on
which the code of section 4 of specs/aggregate-proof-system.md is evaluated. Everything follows section 1 of that
specification. The statements claim that the moduli give fields of the stated sizes, that the embedding and the split
of `E4` over `E2` hold, and that the known answers of section 11 for the Cantor basis hold. -/

open Polynomial

namespace Aggregate.Iop.Fields

open Aggregate.Circuit (K64 xK fK_ne_zero fK_natDegree)

/-- The field `K` of words, GF(2)[X]/(X^64 + X^4 + X^3 + X + 1), with `xK` as the class of X. -/
abbrev K : Type := K64

/-- The element of `K` that the word `w` denotes: the sum of `xK ^ k` over the set bits `k < 64` of `w`. Bits of `w` from
64 on are ignored. -/
noncomputable def word (w : ℕ) : K := ∑ k ∈ Finset.range 64, if w.testBit k then xK ^ k else 0

/-- The basis of `K` over GF(2) given by the powers `xK ^ z` for `z < 64`. Coordinate `z` of an element in this basis is
bit `z` of its word. -/
noncomputable def β : Module.Basis (Fin 64) (ZMod 2) K :=
  (AdjoinRoot.powerBasis fK_ne_zero).basis.reindex
    (finCongr ((AdjoinRoot.powerBasis_dim fK_ne_zero).trans fK_natDegree))

/-- The modulus U^2 + X U + 1 over `K` that defines `E2`, written with Lean's `X` for U and `xK` for X. -/
noncomputable def mod2 : K[X] := X ^ 2 + C xK * X + 1

/-- The modulus Y^4 + Y^3 + (X + 1) Y + 1 over `K` that defines `E4`, written with Lean's `X` for Y and `xK` for X. -/
noncomputable def mod4 : K[X] := X ^ 4 + X ^ 3 + C (xK + 1) * X + 1

/-- The field of two limbs, `K` adjoined a root of `mod2`. The outer proof draws its challenges here. -/
abbrev E2 : Type := AdjoinRoot mod2
/-- The field of four limbs, `K` adjoined a root of `mod4`. The inner proof and the fold of claims draw their challenges
here, and matrix entries lie here. -/
abbrev E4 : Type := AdjoinRoot mod4

/-- The generator U of `E2`, the class of the variable modulo `mod2`. -/
noncomputable def U : E2 := AdjoinRoot.root mod2
/-- The generator Y of `E4`, the class of the variable modulo `mod4`. -/
noncomputable def Y : E4 := AdjoinRoot.root mod4

theorem mod2_monic : mod2.Monic := by unfold mod2; monicity!
theorem mod4_monic : mod4.Monic := by unfold mod4; monicity!

/-- Limb `l` of an element `z` of `E2`: the coefficient of U^l in the remainder of `z` by `mod2`. It is zero for `l` at
least 2. -/
noncomputable def limb2 (z : E2) (l : ℕ) : K := (AdjoinRoot.modByMonicHom mod2_monic z).coeff l

/-- Limb `l` of an element `e` of `E4`: the coefficient of Y^l in the remainder of `e` by `mod4`. It is zero for `l` at
least 4. -/
noncomputable def limb4 (e : E4) (l : ℕ) : K := (AdjoinRoot.modByMonicHom mod4_monic e).coeff l

/-- The element of `E2` whose limbs are the words `w₀` and `w₁`, lowest first. -/
noncomputable def of2 (w₀ w₁ : ℕ) : E2 := algebraMap K E2 (word w₀) + algebraMap K E2 (word w₁) * U

/-- The element of `E4` whose limbs are the words `w₀` to `w₃`, lowest first. -/
noncomputable def of4 (w₀ w₁ w₂ w₃ : ℕ) : E4 :=
  algebraMap K E4 (word w₀) + algebraMap K E4 (word w₁) * Y +
    algebraMap K E4 (word w₂) * Y ^ 2 + algebraMap K E4 (word w₃) * Y ^ 3

/-- The element `u` of `E4` from section 1 of specs/aggregate-proof-system.md, given by its four limbs. It is a root of
U^2 + X U + 1, so it is the image of U in `E4`. -/
noncomputable def u : E4 :=
  of4 0x8e599c5a232d87bc 0x2adec2f6fb57d3df 0xaab608238858a420 0xc034656ab987bbf2

/-- The embedding emb of `E2` in `E4`, which sends z_0 + z_1 U to z_0 + z_1 `u`. It reads z_0 and z_1 as the limbs of its
argument. -/
noncomputable def iota (z : E2) : E4 := algebraMap K E4 (limb2 z 0) + algebraMap K E4 (limb2 z 1) * u

/-- The constant `a` of `E2` from section 1 of specs/aggregate-proof-system.md, given by its two limbs. Together with `b`
it satisfies Y^2 = emb(a) Y + emb(b). -/
noncomputable def a : E2 := of2 0x18ef95c0b8a653e4 0x800000000000000d

/-- The constant `b` of `E2` from section 1 of specs/aggregate-proof-system.md, given by its two limbs. Together with `a`
it satisfies Y^2 = emb(a) Y + emb(b). -/
noncomputable def b : E2 := of2 0xc5c2c5b07b6f896c 0xc034656ab987bbf2

/-- The part e_0 + e_2 b + e_3 a b of an element `e` of `E4` with limbs e_0 to e_3. It is the coordinate of `e` on 1 when
`E4` is read as a space of dimension two over `E2`. -/
noncomputable def p0 (e : E4) : E2 :=
  algebraMap K E2 (limb4 e 0) + algebraMap K E2 (limb4 e 2) * b +
    algebraMap K E2 (limb4 e 3) * (a * b)

/-- The part e_1 + e_2 a + e_3 (b + a^2) of an element `e` of `E4` with limbs e_0 to e_3. It is the coordinate of `e` on Y
when `E4` is read as a space of dimension two over `E2`. -/
noncomputable def p1 (e : E4) : E2 :=
  algebraMap K E2 (limb4 e 1) + algebraMap K E2 (limb4 e 2) * a +
    algebraMap K E2 (limb4 e 3) * (b + a ^ 2)

/-- The map lam_rho of section 1 of specs/aggregate-proof-system.md, which sends `e` to `p0 e + ρ * p1 e`. Steps 5 to 7 of
the outer verifier use it to bring values of the matrices from `E4` to `E2`. -/
noncomputable def lam (ρ : E2) (e : E4) : E2 := p0 e + ρ * p1 e

/-- The Cantor basis element `cb i` of `K`. It applies z to z^2 + z, 63 - i times, to the word 0x9dc338f8399031b4, so `cb
63` is that word and `cb 0` is 1. For `i` above 63 the natural subtraction gives `cb 63`. -/
noncomputable def cb (i : ℕ) : K := (fun z => z ^ 2 + z)^[63 - i] (word 0x9dc338f8399031b4)

/-- The point `cm x` of `K` for a row `x`: the sum of `cb i` over the set bits `i < 64` of `x`. The code of section 4
evaluates at these points. -/
noncomputable def cm (x : ℕ) : K := ∑ i ∈ Finset.range 64, if x.testBit i then cb i else 0

/-- The statement that `K` is the field of words. It claims that `xK` is a root of X^64 + X^4 + X^3 + X + 1, that `K` has
2^64 elements and characteristic 2, and that `β` is the basis of powers of `xK`. It also claims that `word` maps the
integers below 2^64 one to one onto `K`, and that coordinate `z` of `word w` in `β` is bit `z` of `w`. -/
def WordsStmt : Prop :=
  xK ^ 64 + xK ^ 4 + xK ^ 3 + xK + 1 = 0 ∧ Nat.card K = 2 ^ 64 ∧ CharP K 2 ∧
  (∀ z : Fin 64, β z = xK ^ (z : ℕ)) ∧ Set.BijOn word (Set.Iio (2 ^ 64)) Set.univ ∧
  ∀ (w : ℕ) (z : Fin 64), bit β (word w) z = if w.testBit z then 1 else 0

/-- The statement that `mod2` and `mod4` are irreducible, so that `E2` and `E4` are fields of 2^128 and 2^256 elements,
both of characteristic 2. It also claims that each element of `E2` or `E4` equals the sum of its limbs times the
powers of `U` or `Y`. -/
def FieldsStmt : Prop :=
  Irreducible mod2 ∧ Irreducible mod4 ∧ Nat.card E2 = 2 ^ 128 ∧ Nat.card E4 = 2 ^ 256 ∧
  CharP E2 2 ∧ CharP E4 2 ∧
  (∀ z : E2, z = ∑ l ∈ Finset.range 2, algebraMap K E2 (limb2 z l) * U ^ l) ∧
  ∀ e : E4, e = ∑ l ∈ Finset.range 4, algebraMap K E4 (limb4 e l) * Y ^ l

/-- The statement that `u` is a root of U^2 + X U + 1 in `E4`, and that `iota` is an injective ring map from `E2` to `E4`
that fixes `K`. It also claims Y^2 = `iota a` Y + `iota b`. -/
def EmbedStmt : Prop :=
  u ^ 2 + algebraMap K E4 xK * u + 1 = 0 ∧
  (∀ z z' : E2, iota (z + z') = iota z + iota z' ∧ iota (z * z') = iota z * iota z') ∧
  Function.Injective iota ∧ (∀ k : K, iota (algebraMap K E2 k) = algebraMap K E4 k) ∧
  Y ^ 2 = iota a * Y + iota b

/-- The statement that each element `e` of `E4` equals `iota (p0 e) + iota (p1 e) * Y`, and that this is the only such
decomposition. It claims that `lam ρ` is additive and linear over `E2`, so `lam ρ (iota z * e) = z * lam ρ e`. It
claims that `e` is zero when `p0 e` and `p1 e` are both zero. It also gives the limbs of `a * b` and of `b + a ^ 2`. -/
def PartsStmt : Prop :=
  (∀ e : E4, e = iota (p0 e) + iota (p1 e) * Y) ∧
  (∀ (e : E4) (z₀ z₁ : E2), e = iota z₀ + iota z₁ * Y → z₀ = p0 e ∧ z₁ = p1 e) ∧
  (∀ (ρ : E2) (e e' : E4), lam ρ (e + e') = lam ρ e + lam ρ e') ∧
  (∀ (ρ z : E2) (e : E4), lam ρ (iota z * e) = z * lam ρ e) ∧
  (∀ e : E4, p0 e = 0 → p1 e = 0 → e = 0) ∧
  a * b = of2 0x39f6a163d13b42e7 0x4034656ab987bbfe ∧
  b + a ^ 2 = of2 0x5d459aa5b0c6ad77 0x4034656ab987bbff

/-- The statement of the known answers for the Cantor basis: `cb 0` is 1, and `cb 1` and `cb 8` are the words of section
11 of specs/aggregate-proof-system.md. It claims that bit 0 of `cb i` is zero for `i` from 1 to 63, and that `cm` is
one to one on the integers below 2^64. Finally, for `x` below 2^64 and each `j`, the polynomial `sb` of index `j`
(s_0(Z) = Z, s_(i+1) = s_i^2 + s_i) maps `cm x` to `cm (x >>> j)`. -/
def PointsStmt : Prop :=
  cb 0 = 1 ∧ cb 1 = word 0x19c9369f278adc02 ∧ cb 8 = word 0x4087b8cbb37a32ec ∧
  (∀ i, 1 ≤ i → i < 64 → bit β (cb i) 0 = 0) ∧
  Set.InjOn cm (Set.Iio (2 ^ 64)) ∧ ∀ x < 2 ^ 64, ∀ j : ℕ, sb (cm x) j = cm (x >>> j)

end Aggregate.Iop.Fields
