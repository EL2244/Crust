import Graupel.Keygen.Whole.Proof.Laws.Plan
import Graupel.Proof.RowsRing
/-! # Key generation: how far products with the basis elements stretch a vector of coefficients

A product with X^i moves the places up to signs. For a prime r, the products with ζ, …, ζ^(r-1) of a vector on the basis
ζ, …, ζ^(r-1) have squared norms that add up to 2r - 1 times its squared norm, less twice the square of its sum. The
bounds for 7, 11 and 5 multiply over the basis of products. -/
noncomputable section
namespace Graupel.Keygen.Whole
open Classical Finset Function Module
open RingOk (X zeta7 zeta11 place bas)

namespace BasisProduct
section
variable {R ι A B S : Type} [CommRing R] [Fintype ι] [Fintype A] [Fintype B] [Fintype S]
/-- The squared norm of the coefficients on a basis. -/
def square (β : Basis ι ℤ R) (x : R) : ℤ := ∑ k, β.repr x k ^ 2
variable (β : Basis ι ℤ R) (e : A × B ≃ ι) {u : A → R} {w : B → R} (hβ : ∀ a j, β (e (a, j)) = u a * w j)
include hβ
/-- On a basis of products, a multiplier that acts on the first factors by a matrix acts on coefficients by that matrix. -/
theorem repr_mul {z : R} {M : A → A → ℤ} (h : ∀ a, z * u a = ∑ c, M c a • u c) (x : R) (c : A) (j : B) :
    β.repr (z * x) (e (c, j)) = ∑ a, M c a * β.repr x (e (a, j)) := by
  have : z * x = ∑ k, (∑ a, M (e.symm k).1 a * β.repr x (e (a, (e.symm k).2))) • β k := by
    conv_lhs => rw [← β.sum_repr x, mul_sum]
    rw [← e.sum_comp, ← e.sum_comp, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun j _ => ?_
    simp only [e.symm_apply_apply, hβ, mul_smul_comm, ← mul_assoc, h, sum_mul, smul_sum, sum_smul]
    rw [sum_comm]
    exact sum_congr rfl fun c _ => sum_congr rfl fun a _ => by rw [smul_mul_assoc, smul_smul, mul_comm]
  rw [this, β.repr_sum_self]
  simp only [e.symm_apply_apply]
theorem square_le {z : S → R} {M : S → A → A → ℤ} {K : ℤ} (h : ∀ s a, z s * u a = ∑ c, M s c a • u c)
    (hM : ∀ v : A → ℤ, ∑ s, ∑ c, (∑ a, M s c a * v a) ^ 2 ≤ K * ∑ a, v a ^ 2) (x : R) :
    ∑ s, square β (z s * x) ≤ K * square β x := by
  simp only [square, ← e.sum_comp, Fintype.sum_prod_type_right, repr_mul β e hβ (h _)]
  rw [sum_comm, mul_sum]
  exact sum_le_sum fun j _ => hM _
omit hβ
/-- The bound from the sums of products of two columns. -/
theorem of_columns {M : S → A → A → ℤ} {K : ℤ} (h : ∀ a b, ∑ s, ∑ c, M s c a * M s c b = (if a = b then K else 0) - 2)
    (v : A → ℤ) : ∑ s, ∑ c, (∑ a, M s c a * v a) ^ 2 ≤ K * ∑ a, v a ^ 2 := by
  have : ∑ s, ∑ c, (∑ a, M s c a * v a) ^ 2 = ∑ a, ∑ b, (∑ s, ∑ c, M s c a * M s c b) * (v a * v b) := by
    simp only [sq, ← Fintype.sum_prod_type' (α₁ := S) (α₂ := A)]
    simp only [sum_mul_sum]
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun c _ => by ring
  simp only [this, h, sub_mul, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true, ← mul_sum, ← sum_mul, ← sq]
  exact sub_le_self _ (by positivity)
end

/-- The coefficient of z^(g^c) in z^(g^s) z^(g^a), for a root z of prime order r and a generator g modulo r. -/
def root (n g r : ℕ) (s c a : Fin n) : ℤ :=
  (if (g ^ s.val + g ^ a.val) % r = g ^ c.val % r then 1 else 0) - if (g ^ s.val + g ^ a.val) % r = 0 then 1 else 0
theorem root_mul {R : Type} [CommRing R] [IsDomain R] {z : R} {n g r : ℕ} (hz : IsPrimitiveRoot z r) (hr : 1 < r)
    (hi : Injective fun c : Fin n => g ^ c.val % r) (hs : univ.image (fun c : Fin n => g ^ c.val % r) = (range r).erase 0)
    (s a : Fin n) : z ^ g ^ s.val * z ^ g ^ a.val = ∑ c, root n g r s c a • z ^ g ^ c.val := by
  have key (t : ℕ) (ht : t < r) :
      z ^ t = ∑ d ∈ (range r).erase 0, ((if t = d then 1 else 0) - if t = 0 then 1 else 0 : ℤ) • z ^ d := by
    have sum := hz.geom_sum_eq_zero hr
    rw [← add_sum_erase _ _ (mem_range.2 (by omega : 0 < r))] at sum
    simp only [sub_smul, sum_sub_distrib, ite_smul, one_smul, zero_smul, sum_ite_eq, mem_erase, mem_range]
    by_cases h : t = 0
    · subst h
      simpa using eq_neg_of_add_eq_zero_left sum
    · simp [h, ht]
  rw [← pow_add, pow_mod_of_pow_eq_one hz.pow_eq_one, key _ (Nat.mod_lt _ (by omega)), ← hs, sum_image hi.injOn]
  exact sum_congr rfl fun c _ => by rw [root, ← pow_mod_of_pow_eq_one hz.pow_eq_one]
theorem columns7 : ∀ a b : Fin 6, ∑ s, ∑ c, root 6 3 7 s c a * root 6 3 7 s c b = (if a = b then 13 else 0) - 2 := by
  decide +kernel
theorem columns11 : ∀ a b : Fin 10, ∑ s, ∑ c, root 10 2 11 s c a * root 10 2 11 s c b = (if a = b then 21 else 0) - 2 := by
  decide +kernel

theorem X_mul (i a : Fin 256) :
    X ^ i.val * X ^ a.val = ∑ c : Fin 256, (if a + i = c then (-1 : ℤ) ^ ((a.val + i.val) / 256) else 0) • X ^ c.val := by
  simp only [ite_smul, zero_smul, sum_ite_eq, mem_univ, if_true, Fin.val_add]
  conv_lhs => rw [← pow_add, add_comm, ← Nat.div_add_mod (a.val + i.val) 256, pow_add, pow_mul, RingOk.X_half]
  simp
theorem square_X (i : Fin 256) (x : RingOk) : square bas (X ^ i.val * x) ≤ square bas x := by
  have := square_le (S := Unit) (K := 1) bas ((Equiv.prodComm ..).trans place) (u := fun a : Fin 256 => X ^ a.val)
    (w := fun j : Fin 6 × Fin 10 => zeta7 ^ 3 ^ j.1.val * zeta11 ^ 2 ^ j.2.val)
    (fun a j => by rw [RingOk.bas_apply, ← mul_assoc]; exact RingOk.basis_place ..) (fun _ => X_mul i) (fun v => by
      rw [Fintype.sum_unique, one_mul, ← Equiv.sum_comp (Equiv.addRight i)]
      refine (sum_congr rfl fun c _ => ?_).le
      simp only [Equiv.coe_addRight, add_left_inj, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true, mul_pow]
      rw [← pow_mul, mul_comm _ 2, pow_mul, neg_one_sq, one_pow, one_mul]) x
  rwa [Fintype.sum_unique, one_mul] at this
theorem square_seven (x : RingOk) : ∑ a : Fin 6, square bas (zeta7 ^ 3 ^ a.val * x) ≤ 13 * square bas x :=
  square_le bas ((Equiv.prodAssoc ..).symm.trans place) (u := fun a : Fin 6 => zeta7 ^ 3 ^ a.val)
    (w := fun j : Fin 10 × Fin 256 => X ^ j.2.val * zeta11 ^ 2 ^ j.1.val)
    (fun a j => by rw [RingOk.bas_apply, mul_left_comm, ← mul_assoc]; exact RingOk.basis_place ..)
    (root_mul RingOk.zeta7_prim (by norm_num) (by decide) (by decide)) (of_columns (by convert columns7)) x
theorem square_eleven (x : RingOk) : ∑ b : Fin 10, square bas (zeta11 ^ 2 ^ b.val * x) ≤ 21 * square bas x :=
  square_le bas ((Equiv.prodAssoc ..).symm.trans (((Equiv.prodComm ..).prodCongr (.refl _)).trans place))
    (u := fun b : Fin 10 => zeta11 ^ 2 ^ b.val) (w := fun j : Fin 6 × Fin 256 => X ^ j.2.val * zeta7 ^ 3 ^ j.1.val)
    (fun b j => by rw [RingOk.bas_apply, mul_comm]; exact RingOk.basis_place ..)
    (root_mul RingOk.zeta11_prim (by norm_num) (by decide) (by decide)) (of_columns (by convert columns11)) x

theorem invFun_eq (x : RingOk) : invFun RingOk.element x = bas.repr x := by
  refine RingOk.element_bijective.1 ?_
  rw [rightInverse_invFun RingOk.element_bijective.2, ← RingOk.elementL_apply]
  exact (bas.equivFun.symm_apply_apply x).symm
theorem basis_eq (a : Fin 6) (b : Fin 10) (i : Fin 256) (h) :
    RingOk.basis ⟨256 * (finProdFinEquiv (a, b)).val + i, h⟩ = X ^ i.val * (zeta7 ^ 3 ^ a.val * zeta11 ^ 2 ^ b.val) := by
  rw [← mul_assoc, ← RingOk.basis_place]
  exact congrArg _ (Fin.ext (add_comm ..))
theorem square_basis (x : RingOk) (i : Fin 256) :
    ∑ p : Fin 60, square bas (RingOk.basis ⟨256 * p + i, by omega⟩ * x) ≤ 273 * square bas x := by
  rw [← (finProdFinEquiv (m := 6) (n := 10)).sum_comp, Fintype.sum_prod_type_right]
  simp only [basis_eq, mul_assoc]
  calc _ ≤ ∑ b : Fin 10, 13 * square bas (zeta11 ^ 2 ^ b.val * x) :=
        sum_le_sum fun b _ => (sum_le_sum fun a _ => square_X i _).trans (square_seven _)
    _ ≤ _ := by rw [← mul_sum]; linarith [square_eleven x]

theorem square_five (y : Zeta5) : ∑ b, ∑ a, zeta5Mul (Pi.single b 1) y a ^ 2 ≤ 9 * ∑ a, y a ^ 2 := by
  simp [Proof.Rows.times5_eq, Fin.sum_univ_four]
  nlinarith [sq_nonneg (y 0 + y 1 + y 2 + y 3)]
theorem five_single (b : Fin 4) : Proof.Rows.five (Pi.single b 1) = RingSk.zeta5 ^ 2 ^ b.val := by
  rw [Proof.Rows.five, sum_eq_single b (fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_smul]) (by simp),
    Pi.single_eq_same, one_smul]
theorem invFun_parts (b : Fin 4) (y : RingOk) (v : Parts) :
    invFun RingSk.element (RingSk.zeta5 ^ 2 ^ b.val * RingSk.ofOk y * RingSk.element v) =
      partsMul (Pi.single b 1) fun a => invFun RingOk.element (y * RingOk.element (v a)) := by
  refine Proof.Rows.elt_bijective.1 ?_
  rw [rightInverse_invFun Proof.Rows.elt_bijective.2, Proof.Rows.elt_times, five_single, Proof.Rows.elt_parts,
    Proof.Rows.elt_parts, mul_assoc, mul_sum]
  refine congrArg _ (sum_congr rfl fun a _ => ?_)
  rw [rightInverse_invFun RingOk.element_bijective.2, map_mul, mul_left_comm]
end BasisProduct
open BasisProduct

theorem spreadOk : SpreadOk := fun v i => by
  have := square_basis (RingOk.element v) i
  simp only [square, ← invFun_eq, leftInverse_invFun RingOk.element_bijective.1 v] at this
  exact this
theorem spreadSk : SpreadSk := fun v i => by
  simp only [invFun_parts, partsMul]
  rw [sum_comm]
  calc _ ≤ ∑ p : Fin 60, 9 * ∑ a, ∑ k,
        invFun RingOk.element (RingOk.basis ⟨256 * p + i, by omega⟩ * RingOk.element (v a)) k ^ 2 := by
        refine sum_le_sum fun p _ => ?_
        rw [sum_comm (s := (univ : Finset (Fin 4))) (t := (univ : Finset (Fin 15360))), mul_sum,
          sum_congr rfl fun b _ => sum_comm, sum_comm]
        exact sum_le_sum fun k _ => square_five _
    _ ≤ _ := by
        rw [← mul_sum, sum_comm, show (2457 : ℤ) = 9 * 273 by norm_num, mul_assoc, mul_sum univ _ (273 : ℤ)]
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => spreadOk (v a) i) (by norm_num)
end Graupel.Keygen.Whole
