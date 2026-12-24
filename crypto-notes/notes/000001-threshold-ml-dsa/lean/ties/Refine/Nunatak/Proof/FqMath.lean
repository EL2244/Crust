import Refine.Nunatak.FqField
/-! # Products, the Frobenius map and inverses in ZMod q[x]/(x^11 - 2), by coefficients -/
noncomputable section
namespace Refine.Nunatak.Keygen.Eleven
open Polynomial Common Finset

abbrev ι : Fq →+* FqE := AdjoinRoot.of fqMod
abbrev ω : FqE := AdjoinRoot.root fqMod

/-- The element whose coefficients are the first 11 values. -/
def ev (c : ℕ → Fq) : FqE := fqOf fun i => c i.val
theorem ev_eq (c : ℕ → Fq) : ev c = ∑ i ∈ range 11, ι (c i) * ω ^ i :=
  Fin.sum_univ_eq_sum_range (fun i => ι (c i) * ω ^ i) 11
theorem ev_congr {a b : ℕ → Fq} (h : ∀ i < 11, a i = b i) : ev a = ev b := congrArg fqOf (funext fun i => h i i.isLt)
theorem ev_inj {a b : ℕ → Fq} (h : ev a = ev b) (i : ℕ) (hi : i < 11) : a i = b i := congrFun (fqOf_injective h) ⟨i, hi⟩
theorem ev_add (a b : ℕ → Fq) : ev (fun i => a i + b i) = ev a + ev b := by
  simp only [ev_eq, map_add, add_mul, sum_add_distrib]
theorem ev_sub (a b : ℕ → Fq) : ev (fun i => a i - b i) = ev a - ev b := by
  simp only [ev_eq, map_sub, sub_mul, sum_sub_distrib]
theorem ev_scale (a : ℕ → Fq) (b : Fq) : ev (fun i => a i * b) = ev a * ι b := by
  simp only [ev_eq, map_mul, sum_mul]; exact sum_congr rfl fun _ _ => by ring
theorem ev_const (b : Fq) : ev (fun i => if i = 0 then b else 0) = ι b := by simp [ev_eq, sum_range_succ]
theorem ev_zero : ev (fun _ => 0) = 0 := by simp [ev_eq]
theorem wrap {R : Type} [CommRing R] (r : R) (h : r ^ 11 = 2) (a b : ℕ → R) :
    ∑ k ∈ range 11, (∑ i ∈ range (k + 1), a i * b (k - i) + ∑ i ∈ Ico (k + 1) 11, a i * (2 * b (k + 11 - i))) * r ^ k =
      (∑ i ∈ range 11, a i * r ^ i) * ∑ i ∈ range 11, b i * r ^ i := by
  have h' := congrArg ((∑ k ∈ range 10, (∑ i ∈ Ico (k + 1) 11, a i * b (k + 11 - i)) * r ^ k) * ·) h
  simp only [sum_Ico_eq_sum_range, sum_range_succ, sum_range_zero, Nat.reduceAdd, Nat.reduceSub, zero_add] at h' ⊢
  linear_combination -h'
theorem ev_mul (a b : ℕ → Fq) :
    ev (fun k => ∑ i ∈ range (k + 1), a i * b (k - i) + ∑ i ∈ Ico (k + 1) 11, a i * (2 * b (k + 11 - i))) = ev a * ev b := by
  simp only [ev_eq, map_add, map_sum, map_mul, map_ofNat]
  exact wrap _ (root_pow.trans (map_ofNat _ 2)) (fun i => ι (a i)) fun i => ι (b i)

instance : CharP FqE q := charP_of_injective_ringHom of_injective q
theorem root_frob (j : ℕ) : ω ^ q ^ j = ι (4690951 ^ j) * ω := by
  induction j with
  | zero => simp
  | succ j ih =>
    have one : ω ^ q = ι 4690951 * ω := by
      refine (congrArg (ω ^ ·) (show q = 11 * 761856 + 1 by norm_num [q])).trans ?_
      rw [pow_succ, pow_mul, root_pow, ← map_pow, two_pow]
    rw [pow_succ q, pow_mul, ih, mul_pow, ← map_pow, ZMod.pow_card, one, pow_succ, map_mul, mul_assoc]
theorem ev_frob (a : ℕ → Fq) (j : ℕ) : ev (fun i => a i * (4690951 ^ j) ^ i) = ev a ^ q ^ j := by
  rw [ev_eq, ev_eq, sum_pow_char_pow]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_pow, ← map_pow, ZMod.pow_card_pow, pow_right_comm ω, root_frob, mul_pow, ← map_pow, map_mul, mul_assoc]
theorem zeta_ne (i : ℕ) (h₁ : 0 < i) (h : i < 11) : (4690951 : Fq) ^ i ≠ 1 := by
  have e : (4690951 : Fq) ^ i = ((4690951 ^ i : ℕ) : Fq) := by push_cast; rfl
  rw [e, ← Nat.cast_one]
  refine cast_ne ?_
  interval_cases i <;> norm_num [q]
/-- An element that the Frobenius map fixes is a constant. -/
theorem fixed_const {n : ℕ → Fq} (h : ev n ^ q = ev n) : ev n = ι (n 0) := by
  rw [← ev_const]
  refine ev_congr fun i hi => ?_
  split_ifs with e
  · rw [e]
  · have := ev_inj ((ev_frob n 1).trans ((congrArg (ev n ^ ·) (pow_one q)).trans h)) i hi
    rw [pow_one] at this
    by_contra z
    exact zeta_ne i (Nat.pos_of_ne_zero e) hi (mul_left_cancel₀ z (this.trans (mul_one _).symm))
/-- The other ten conjugates, over the norm, give the inverse. -/
theorem norm_inv (x : FqE) {n : ℕ → Fq} (h : ev n = x * ∏ j ∈ Ico 1 11, x ^ q ^ j) :
    (∏ j ∈ Ico 1 11, x ^ q ^ j) * ι (n 0 ^ (q - 2)) = x⁻¹ := by
  by_cases z : x = 0
  · rw [z, inv_zero, prod_eq_zero (i := 1) (f := fun j => (0 : FqE) ^ q ^ j) (by simp) (zero_pow (pow_ne_zero _ (by norm_num [q]))), zero_mul]
  have last : x ^ q ^ 11 = x := by rw [← card_FqE]; exact FiniteField.pow_card x
  have fix : ev n ^ q = ev n := by
    rw [h, mul_pow, ← prod_pow]
    simp only [← pow_mul, ← pow_succ]
    rw [prod_Ico_add' (fun j => x ^ q ^ j) 1 11 1, prod_Ico_succ_top (by norm_num), last,
      prod_eq_prod_Ico_succ_bot (show 1 < 11 by norm_num), pow_one]
    ring
  have c := fixed_const fix
  have n0 : n 0 ≠ 0 := fun e => by
    rw [e, map_zero, h] at c
    exact mul_ne_zero z (prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ z) c
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← mul_assoc, ← h, c, ← map_mul, ← pow_succ', show q - 2 + 1 = q - 1 by norm_num [q],
    ZMod.pow_card_sub_one_eq_one n0, map_one]

end Refine.Nunatak.Keygen.Eleven
