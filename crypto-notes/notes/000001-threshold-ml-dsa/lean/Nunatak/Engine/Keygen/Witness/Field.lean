import Nunatak.Engine.Keygen.Statement.Basic
/-! # The field of the design

The design runs the proofs of key generation over `ℤ_q[x]/(x^11 - 2)`, with the constants `0` to `2^16 - 1` as nodes. This
file shows that it is a field for `Statement.Basic` (`design`) with `q^11` elements, so that the premise of `Realizes`
on the size of the field holds at the design's parameters. The polynomial is irreducible because 11 divides `q - 1` and
`2^((q - 1)/11) mod q = 4690951 ≠ 1`, so 2 is no 11th power modulo `q`. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Witness
open Polynomial Common

instance primeQ : Fact (Nat.Prime q) := ⟨by norm_num [q]⟩

/-- `b ^ e mod m` by squaring, with the bits of `e` read from the top, after the value `acc`. -/
def powBits (m b : ℕ) : List Bool → ℕ → ℕ
  | [], acc => acc
  | x :: xs, acc => powBits m b xs (acc * acc * (if x then b else 1) % m)
/-- The number whose bits, read from the top, are `xs` after those of `n`. -/
def ofBits : List Bool → ℕ → ℕ
  | [], n => n
  | x :: xs, n => ofBits xs (2 * n + if x then 1 else 0)

theorem powBits_eq (m b : ℕ) : ∀ (xs : List Bool) (acc n : ℕ), acc % m = b ^ n % m →
    powBits m b xs acc % m = b ^ ofBits xs n % m
  | [], acc, n, h => h
  | x :: xs, acc, n, h => by
    refine powBits_eq m b xs _ _ ?_
    have hm : acc ≡ b ^ n [MOD m] := h
    have h2 : acc * acc * (if x then b else 1) ≡ b ^ n * b ^ n * (if x then b else 1) [MOD m] :=
      (hm.mul hm).mul_right _
    rw [Nat.mod_mod]
    calc acc * acc * (if x then b else 1) % m = b ^ n * b ^ n * (if x then b else 1) % m := h2
      _ = b ^ (2 * n + if x then 1 else 0) % m := by
        congr 1
        cases x <;> simp [pow_add, two_mul]

/-- The bits of `761856 = (q - 1)/11`, from the top. -/
def bits : List Bool := [true, false, true, true, true, false, true, false, false, false, false, false, false, false,
  false, false, false, false, false, false]

theorem ofBits_bits : ofBits bits 0 = 761856 := by decide

theorem two_pow : (2 : ZMod q) ^ 761856 = 4690951 := by
  have h := powBits_eq q 2 bits 1 0 (by norm_num [q])
  rw [ofBits_bits] at h
  have e : powBits q 2 bits 1 = 4690951 := by decide
  rw [e] at h
  have : ((2 ^ 761856 % q : ℕ) : ZMod q) = (2 : ZMod q) ^ 761856 := by rw [ZMod.natCast_mod]; push_cast; rfl
  rw [← this, ← h]
  rfl

/-- 2 is no 11th power modulo `q`. -/
theorem not_eleventh (b : ZMod q) : b ^ 11 ≠ 2 := by
  intro h
  have hb : b ≠ 0 := by
    rintro rfl
    revert h
    decide
  have h1 := ZMod.pow_card_sub_one_eq_one hb
  have : (2 : ZMod q) ^ 761856 = 1 := by
    rw [← h, ← pow_mul]
    simpa [q] using h1
  rw [two_pow] at this
  revert this
  decide

instance irreducible : Fact (Irreducible (X ^ 11 - C (2 : ZMod q))) :=
  ⟨X_pow_sub_C_irreducible_of_prime (by norm_num) not_eleventh⟩

/-- The design's field `ℤ_q[x]/(x^11 - 2)`. -/
abbrev Eq11 := AdjoinRoot (X ^ 11 - C (2 : ZMod q))

theorem poly_ne : (X ^ 11 - C (2 : ZMod q)) ≠ 0 := (irreducible.out).ne_zero

theorem natDegree_poly : (X ^ 11 - C (2 : ZMod q)).natDegree = 11 := by
  rw [natDegree_sub_C, natDegree_X_pow]

instance : Module.Finite (ZMod q) Eq11 := (AdjoinRoot.powerBasis poly_ne).finite
instance : Finite Eq11 := Module.finite_of_finite (ZMod q)
instance : Fintype Eq11 := Fintype.ofFinite _

theorem card_eq11 : Fintype.card Eq11 = q ^ 11 := by
  rw [Module.card_fintype (AdjoinRoot.powerBasis poly_ne).basis, ZMod.card, Fintype.card_fin,
    AdjoinRoot.powerBasis_dim, natDegree_poly]

/-- The node `k`: the constant `k`. -/
def node (k : Fin (2 ^ 16)) : Eq11 := algebraMap (ZMod q) Eq11 (k.val : ZMod q)

theorem node_inj : Function.Injective node := by
  intro a b h
  have h' := (algebraMap (ZMod q) Eq11).injective h
  have ha : a.val < q := lt_trans a.isLt (by norm_num [q])
  have hb : b.val < q := lt_trans b.isLt (by norm_num [q])
  have := (ZMod.natCast_eq_natCast_iff' a.val b.val q).mp h'
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact Fin.ext this

/-- **The design's field** for the proofs of key generation. -/
def design : FieldQ where
  E := Eq11
  dec := Classical.decEq _
  φ := algebraMap (ZMod q) Eq11
  nd := node
  nd_inj := node_inj

/-- The design's field has `q^11` elements, far more than `2^16`. -/
theorem design_card : Fintype.card design.E = q ^ 11 ∧ 2 ^ 16 < Fintype.card design.E := by
  have : Fintype.card design.E = q ^ 11 := card_eq11
  exact ⟨this, by rw [this]; norm_num [q]⟩

end Nunatak.Engine.Keygen.Witness
