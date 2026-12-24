import Refine.GlazeLasting.Proof.Ring.Consts
import Refine.GlazeLasting.Proof.Ring.Base
import Refine.GlazeLasting.Proof.Ring.Math
/-! # backward undoes forward -/
set_option maxRecDepth 20000
namespace Refine.GlazeLasting.Ring
open Finset Refine.Moulin.Slots

theorem psi_order : IsPrimitiveRoot psi 512 := by
  have h : orderOf psi = 2 ^ (8 + 1) := orderOf_eq_prime_pow (by
    rw [show 2 ^ 8 = 256 by rfl, psi_half]; intro h
    have : ((2 : ℕ) : ZQ) = 0 := by push_cast; linear_combination -h
    exact absurd (Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 Q).1 this)) (by decide)) (by
    rw [show 2 ^ (8 + 1) = 256 * 2 by rfl, pow_mul, psi_half]; ring)
  exact (show 2 ^ (8 + 1) = 512 by rfl) ▸ h ▸ IsPrimitiveRoot.orderOf psi
theorem sum_brv (g : ℕ → ZQ) : ∑ i ∈ range 256, g (brv i) = ∑ i ∈ range 256, g i :=
  sum_nbij' brv brv (fun i hi => mem_range.2 (brv_lt i (mem_range.1 hi))) (fun i hi => mem_range.2 (brv_lt i (mem_range.1 hi)))
    (fun i hi => brv_brv i (mem_range.1 hi)) (fun i hi => brv_brv i (mem_range.1 hi)) fun _ _ => rfl
theorem n_ne : (256 : ZQ) ≠ 0 := fun h =>
  absurd (Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 256 Q).1 (by exact_mod_cast h))) (by decide)
theorem roots_sum {u w : ℕ} (hu : u < 256) (hw : w < 256) : ∑ i ∈ range 256, root i ^ w / root i ^ u = if w = u then 256 else 0 := by
  have ne := psi_ne
  split_ifs with c
  · subst c
    rw [sum_congr rfl (g := fun _ => 1) fun i _ => div_self (a := root i ^ w) (pow_ne_zero _ (pow_ne_zero _ ne))]; simp
  · have e : ∀ i ∈ range 256, root i ^ w / root i ^ u = psi ^ w / psi ^ u * (psi ^ (2 * w) / psi ^ (2 * u)) ^ brv i := fun i hi => by
      rw [root, brv_eq i (mem_range.1 hi), div_pow, div_mul_div_comm]; congr 1 <;> ring
    rw [sum_congr rfl e, ← mul_sum, sum_brv fun i => (psi ^ (2 * w) / psi ^ (2 * u)) ^ i]
    have one : psi ^ 512 = 1 := psi_order.pow_eq_one
    have r1 : psi ^ (2 * w) / psi ^ (2 * u) ≠ 1 := fun h =>
      c (by have := psi_order.pow_inj (show 2 * w < 512 by omega) (show 2 * u < 512 by omega) (div_eq_one_iff_eq (pow_ne_zero _ ne) |>.1 h); omega)
    rw [geom_sum_eq r1, div_pow, ← pow_mul, ← pow_mul, show 2 * w * 256 = 512 * w by ring, show 2 * u * 256 = 512 * u by ring, pow_mul, pow_mul psi 512, one]
    simp
theorem each_get {n m : ℕ} (g : ℕ → ℕ → ZQ) (h : m < n) : (each n g)[m]! = g (m / 256) (m % 256) := map_range_get _ h
theorem undoes (x : List ZQ) (hn : 256 ∣ x.length) : backward (forward x) = x := by
  have l : (forward x).length = x.length := by simp [forward, each]
  refine List.ext_getElem (by simp [backward, forward, each]) fun m h1 h2 => ?_
  rw [← getElem!_pos _ m h1, ← getElem!_pos _ m h2, backward, l, each_get _ h2, div_eq_iff n_ne]
  have e : ∀ i ∈ range 256, (forward x)[256 * (m / 256) + i]! / root i ^ (m % 256) =
      ∑ w ∈ range 256, x[256 * (m / 256) + w]! * (root i ^ w / root i ^ (m % 256)) := fun i hi => by
    have := mem_range.1 hi
    rw [forward, each_get _ (by omega), show (256 * (m / 256) + i) / 256 = m / 256 by omega, show (256 * (m / 256) + i) % 256 = i by omega, sum_div]
    exact sum_congr rfl fun w _ => mul_div_assoc ..
  rw [sum_congr rfl e, sum_comm, sum_eq_single (m % 256)]
  · rw [← mul_sum, roots_sum (by omega) (by omega), if_pos rfl, Nat.div_add_mod]
  · intro w hw ne; rw [← mul_sum, roots_sum (by omega) (mem_range.1 hw), if_neg ne, mul_zero]
  · intro h; exact absurd (mem_range.2 (by omega)) h
end Refine.GlazeLasting.Ring
