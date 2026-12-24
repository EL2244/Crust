import Common.Hops.Statement.ExpandA
import Common.Tools.RingSlots
/-! # The transform and its inverse -/
namespace Common.ExpandA
open Finset
/-- The primitive 512th root of unity of the standard. -/
abbrev root : Fq := 1753
theorem root_256 : root ^ 256 = -1 := by decide +kernel
theorem root_512 : root ^ 512 = 1 := by decide +kernel
theorem order_root : orderOf root = 512 := by
  have h : (2 : ℕ) ^ (8 + 1) = 512 := by norm_num
  rw [← h]
  refine orderOf_eq_prime_pow (p := 2) (n := 8) ?_ ?_
  · rw [show (2 : ℕ) ^ 8 = 256 by norm_num, root_256]; decide
  · rw [h, root_512]
theorem root_pow_eq_one {m : ℕ} : root ^ m = 1 ↔ 512 ∣ m := by rw [← order_root]; exact orderOf_dvd_iff_pow_eq_one.symm
theorem brv_lt : ∀ i : Fin 256, brv i < 256 := by rewrite [brv_fun]; decide +kernel
theorem brv_brv : ∀ i : Fin 256, brv (brv i) = i := by rewrite [brv_fun]; decide +kernel
def brvPerm : Equiv.Perm (Fin 256) :=
  Function.Involutive.toPerm (fun i => ⟨brv i, brv_lt i⟩) fun i => Fin.ext (brv_brv i)
theorem zeta_pow (i : Fin 256) (m : ℕ) : zeta i ^ m = root ^ m * (root ^ (2 * m)) ^ brv i := by
  unfold zeta; rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
theorem sum_zeta (m : ℕ) : ∑ i, zeta i ^ m = root ^ m * ∑ t ∈ range 256, (root ^ (2 * m)) ^ t := by
  simp_rw [zeta_pow, ← mul_sum]
  generalize root ^ (2 * m) = r
  rw [← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp brvPerm (fun t : Fin 256 => r ^ t.val)]
  rfl
theorem sum_zeta_of (m : ℕ) (h1 : 256 < m) (h2 : m < 768) : ∑ i, zeta i ^ m = if m = 512 then 256 else 0 := by
  rw [sum_zeta]
  split_ifs with e
  · subst e
    have : root ^ (2 * 512) = 1 := by rw [root_pow_eq_one]; norm_num
    rw [this, root_512]; simp
  · have r1 : root ^ (2 * m) ≠ 1 := fun h => by
      rw [root_pow_eq_one] at h; omega
    rw [geom_sum_eq r1, ← pow_mul, show 2 * m * 256 = 512 * m by ring, pow_mul, root_512, one_pow, sub_self, zero_div, mul_zero]
theorem inv256 : (8347681 : Fq) * 256 = 1 := by decide +kernel
theorem intt_ntt (w : Poly) : intt (ntt w) = w := by
  funext j
  (rewrite [intt_fun]; beta_reduce; rewrite [ntt_fun]; beta_reduce)
  have e : ∀ i : Fin 256, (∑ k : Fin 256, w k * zeta i ^ k.val) * zeta i ^ (512 - j.val) =
      ∑ k : Fin 256, w k * zeta i ^ (k.val + (512 - j.val)) := fun i => by
    rw [sum_mul]; exact sum_congr rfl fun k _ => by rw [pow_add]; ring
  simp_rw [e]
  rw [sum_comm]
  simp_rw [← mul_sum]
  have s : ∀ k : Fin 256, ∑ i, zeta i ^ (k.val + (512 - j.val)) = if k = j then 256 else 0 := fun k => by
    have hk := k.isLt; have hj := j.isLt
    rw [sum_zeta_of _ (by omega) (by omega)]
    by_cases h : k = j
    · subst h; rw [if_pos (by omega), if_pos rfl]
    · have : k.val ≠ j.val := fun x => h (Fin.ext x)
      rw [if_neg (by omega), if_neg h]
  simp_rw [s, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
  rw [mul_comm (w j), ← mul_assoc, inv256, one_mul]
theorem leftInverse : Function.LeftInverse intt ntt := intt_ntt
theorem rightInverse : Function.RightInverse intt ntt := by
  have inj : Function.Injective ntt := leftInverse.injective
  have sur : Function.Surjective ntt := Finite.injective_iff_surjective.1 inj
  intro a
  obtain ⟨w, rfl⟩ := sur a
  rw [intt_ntt]
theorem zeta_half (i : Fin 256) : zeta i ^ 256 = -1 := by
  have h : (1753 : Fq) ^ 256 = -1 := by decide +kernel
  rw [zeta, ← pow_mul, mul_comm, pow_mul, h, pow_succ, pow_mul]; simp
theorem ties : Tied := by
  refine ⟨by decide +kernel, fun a v => funext fun i => ?_⟩
  simp only [ntt_form, ringMul, Pi.mul_apply, sum_mul]
  simp only [mul_sum]
  rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun j e : Fin 256 => a j * zeta i ^ j.val * (v (finProdFinEquiv (0, e)) * zeta i ^ e.val))]
  refine sum_congr rfl fun e _ => ?_
  refine Fintype.sum_equiv (Equiv.subRight e) _ _ fun k => ?_
  simp only [Equiv.subRight_apply]
  split_ifs with h
  · have : k.val = (k - e).val + e.val := by rw [Fin.sub_val_of_le h]; have := Fin.le_def.1 h; omega
    conv_lhs => rw [this, pow_add]
    ring
  · have : (k - e).val + e.val = k.val + 256 := by
      have := Fin.lt_def.1 (not_le.1 h); rw [Fin.sub_def]; simp only; omega
    have z : zeta i ^ (k - e).val * zeta i ^ e.val = -zeta i ^ k.val := by rw [← pow_add, this, pow_add, zeta_half]; ring
    linear_combination -(a (k - e) * v (finProdFinEquiv (0, e))) * z
end Common.ExpandA
