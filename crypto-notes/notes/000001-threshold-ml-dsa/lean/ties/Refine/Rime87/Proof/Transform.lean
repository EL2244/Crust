import Rime.Mldsa87.Proof.HashBytes.WideSpec
import Rime.Mldsa87.Masked.Model.Functions
import Fips204.Proof.Transform
/-! # The model's transform and its inverse are those of FIPS 204 -/
namespace Rime.Mldsa87.MaskedForm.Tie.Transform
open Finset Common Rime.Mldsa87.Wide
abbrev z : Fq := 1753
theorem z_256 : z ^ 256 = -1 := by decide +kernel
theorem z_512 : z ^ 512 = 1 := by decide +kernel
theorem order_z : orderOf z = 512 := by
  have h : (2 : ℕ) ^ (8 + 1) = 512 := by norm_num
  rw [← h]
  refine orderOf_eq_prime_pow (p := 2) (n := 8) ?_ ?_
  · rw [show (2 : ℕ) ^ 8 = 256 by norm_num, z_256]; decide
  · rw [h, z_512]
theorem z_pow_eq_one {m : ℕ} : z ^ m = 1 ↔ 512 ∣ m := by rw [← order_z]; exact orderOf_dvd_iff_pow_eq_one.symm
theorem brv_lt : ∀ i : Fin 256, brv i < 256 := by rewrite [brv_fun]; decide +kernel
theorem brv_brv : ∀ i : Fin 256, brv (brv i) = i := by rewrite [brv_fun]; decide +kernel
def brvPerm : Equiv.Perm (Fin 256) :=
  Function.Involutive.toPerm (fun i => ⟨brv i, brv_lt i⟩) fun i => Fin.ext (brv_brv i)
theorem zeta_pow (i : Fin 256) (m : ℕ) : zeta i ^ m = z ^ m * (z ^ (2 * m)) ^ brv i := by
  unfold zeta; rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
theorem sum_zeta (m : ℕ) : ∑ i, zeta i ^ m = z ^ m * ∑ t ∈ range 256, (z ^ (2 * m)) ^ t := by
  simp_rw [zeta_pow, ← mul_sum]
  generalize z ^ (2 * m) = r
  rw [← Fin.sum_univ_eq_sum_range, ← Equiv.sum_comp brvPerm (fun t : Fin 256 => r ^ t.val)]
  rfl
theorem sum_zeta_of (m : ℕ) (h1 : 256 < m) (h2 : m < 768) : ∑ i, zeta i ^ m = if m = 512 then 256 else 0 := by
  rw [sum_zeta]
  split_ifs with e
  · subst e
    have : z ^ (2 * 512) = 1 := by rw [z_pow_eq_one]; norm_num
    rw [this, z_512]; simp
  · have r1 : z ^ (2 * m) ≠ 1 := fun h => by
      rw [z_pow_eq_one] at h; omega
    rw [geom_sum_eq r1, ← pow_mul, show 2 * m * 256 = 512 * m by ring, pow_mul, z_512, one_pow, sub_self, zero_div, mul_zero]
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
theorem rightInverse : Function.RightInverse intt ntt := by
  have inj : Function.Injective ntt := Function.LeftInverse.injective intt_ntt
  have sur : Function.Surjective ntt := Finite.injective_iff_surjective.1 inj
  intro a
  obtain ⟨w, rfl⟩ := sur a
  rw [intt_ntt]
theorem brv_eq : ∀ i : Fin 256, Fips204.Ntt.brv i = brv i := by decide +kernel
/-- FIPS 204's transform of the model's inverse transform of a is a. -/
theorem ntt_intt (a : Poly) : Fips204.ntt (Vector.ofFn (intt a)) = Vector.ofFn a := by
  refine Fips204.get_ext ?_
  rw [Fips204.ntt_get]
  funext i
  have := congrFun (rightInverse a) i
  have g (w : Poly) : (Vector.ofFn w).get = w := funext fun k => Vector.getElem_ofFn ..
  rw [g, g, ← this, Fips204.Ntt.ntt, Fips204.Ntt.root, brv_eq, ntt_form]
  rfl
end Rime.Mldsa87.MaskedForm.Tie.Transform
