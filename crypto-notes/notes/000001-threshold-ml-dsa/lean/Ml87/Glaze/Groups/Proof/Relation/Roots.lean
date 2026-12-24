import Ml87.Glaze.Groups.Statement.Relation
import Ml87.Glaze.Centred.Game.Proof.Argument.LiftSound
-- A copy of `Ml87.Glaze.Joined.Proof.Relation.Roots` for keys on small groups.
/-! # Values at the roots of `X²⁵⁶ + 1` modulo `P`, and Parseval's identity -/
noncomputable section
namespace Glaze.Game.Joined.Relation
open Finset JointTest

def psi : Score := 148483674554 ^ 256
theorem psi_half : psi ^ 256 = -1 := by
  show ((148483674554 : ZMod 16476570255361) ^ 256) ^ 256 = -1
  reduce_mod_char
theorem small_ne {n : ℕ} (a : 0 < n) (b : n < 16476570255361) : (n : Score) ≠ 0 := fun e =>
  absurd (Nat.le_of_dvd a ((ZMod.natCast_eq_zero_iff _ _).1 e)) (not_le.2 b)
theorem psi_order : orderOf psi = 2 ^ 9 := by
  refine orderOf_eq_prime_pow (n := 8) (fun e => small_ne (n := 2) (by norm_num) (by norm_num) ?_) ?_
  · rw [show 2 ^ 8 = 256 from rfl, psi_half] at e
    push_cast; linear_combination -e
  · rw [show 2 ^ (8 + 1) = 256 * 2 from rfl, pow_mul, psi_half]; norm_num
theorem zeta_pow (j : ℕ) : zeta j ^ 256 = -1 := by
  rw [zeta, ← pow_mul, mul_comm, pow_mul]
  exact (congrArg (· ^ (2 * j + 1)) psi_half).trans (Odd.neg_one_pow ⟨j, rfl⟩)
theorem inv_pow_half {x : Score} (h : x ^ 256 = -1) : x⁻¹ ^ 256 = -1 := by rw [inv_pow, h, inv_neg, inv_one]
theorem root_ne {x : Score} (h : x ^ 256 = -1) : x ≠ 0 := by rintro rfl; simp at h

theorem telescope {x y : Score} (h : x * y = 1) (n : ℕ) : (x - y) * ∑ j ∈ range n, (x ^ (2 * j + 1) + y ^ (2 * j + 1)) = x ^ (2 * n) - y ^ (2 * n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add, ih]; linear_combination (y ^ (2 * n) - x ^ (2 * n)) * h
theorem power_sum {m : ℕ} (a : 0 < m) (b : m < 256) : ∑ j : Fin 128, (zeta j ^ m + (zeta j)⁻¹ ^ m) = 0 := by
  have p : psi ^ m * (psi ^ m)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero _ (root_ne psi_half))
  have t := telescope p 128
  have e : (psi ^ m) ^ (2 * 128) = (psi ^ m)⁻¹ ^ (2 * 128) := by
    rw [← inv_pow, ← pow_mul, ← pow_mul, mul_comm m, pow_mul, pow_mul psi⁻¹, psi_half, inv_pow_half psi_half]
  rw [e, sub_self, mul_eq_zero, sub_eq_zero] at t
  rcases t with t | t
  · rw [← t, ← pow_add, ← orderOf_dvd_iff_pow_eq_one, psi_order] at p
    have := Nat.le_of_dvd (by omega) p
    omega
  · rw [Fin.sum_univ_eq_sum_range fun j => zeta j ^ m + (zeta j)⁻¹ ^ m, ← t]
    refine sum_congr rfl fun j _ => ?_
    simp only [zeta, psi, inv_pow, ← pow_mul, mul_assoc, mul_comm m]
theorem kernel (s t : Fin 256) : ∑ j : Fin 128, (zeta j ^ s.val * (zeta j)⁻¹ ^ t.val + (zeta j)⁻¹ ^ s.val * zeta j ^ t.val) = if s = t then 256 else 0 := by
  wlog h : t.val ≤ s.val generalizing s t
  · simpa only [eq_comm (a := t), mul_comm, add_comm] using this t s (by omega)
  obtain ⟨m, e⟩ := Nat.exists_eq_add_of_le h
  have (j : Fin 128) : zeta j ^ s.val * (zeta j)⁻¹ ^ t.val + (zeta j)⁻¹ ^ s.val * zeta j ^ t.val = zeta j ^ m + (zeta j)⁻¹ ^ m := by
    have : zeta j ^ t.val * (zeta j)⁻¹ ^ t.val = 1 := by rw [← mul_pow, mul_inv_cancel₀ (root_ne (zeta_pow j)), one_pow]
    rw [e, pow_add, pow_add]; linear_combination (zeta j ^ m + (zeta j)⁻¹ ^ m) * this
  rw [sum_congr rfl fun j _ => this j]
  split_ifs with d
  · obtain rfl : m = 0 := by have := congrArg Fin.val d; omega
    norm_num
  · exact power_sum (Nat.pos_of_ne_zero fun z => d (Fin.ext (by omega))) (by omega)
/-- Parseval's identity modulo `P`. -/
theorem parseval (u v : Fin 256 → Score) :
    ∑ j : Fin 128, (valueAt u (zeta j) * valueAt v (zeta j)⁻¹ + valueAt u (zeta j)⁻¹ * valueAt v (zeta j)) = 256 * ∑ t, u t * v t := by
  have (j : Fin 128) : valueAt u (zeta j) * valueAt v (zeta j)⁻¹ + valueAt u (zeta j)⁻¹ * valueAt v (zeta j) =
      ∑ s, ∑ t, u s * v t * (zeta j ^ s.val * (zeta j)⁻¹ ^ t.val + (zeta j)⁻¹ ^ s.val * zeta j ^ t.val) := by
    simp only [valueAt, smul_eq_mul, sum_mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [sum_congr rfl fun j _ => this j, sum_comm, mul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  simp only [← mul_sum, kernel, mul_ite, mul_zero, sum_ite_eq, mem_univ, if_true]
  exact mul_comm ..
theorem sum_wrap {n : ℕ} [NeZero n] {x : Score} (h : x ^ n = -1) (a : Fin n → Score) (e : Fin n) :
    ∑ k, x ^ k.val * (if e ≤ k then a (k - e) else -a (k - e)) = x ^ e.val * ∑ u, x ^ u.val * a u := by
  rw [← Equiv.sum_comp (Equiv.addRight e), mul_sum]
  refine sum_congr rfl fun u _ => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  have hu := u.2; have s := Fin.val_add_eq_ite u e
  split_ifs at s ⊢ with d d' d' <;> rw [Fin.le_def] at *
  · omega
  · rw [s]; ring
  · have : x ^ u.val * x ^ e.val = -x ^ (u + e).val := by
      rw [← pow_add, show u.val + e.val = (u + e).val + n by omega, pow_add, h]; ring
    linear_combination -a u * this
  · omega
theorem valueAt_mul {x : Score} (h : x ^ 256 = -1) (a c : Fin 256 → Score) : valueAt (polyMul a c) x = valueAt a x * valueAt c x := by
  simp only [valueAt, polyMul, smul_eq_mul, mul_sum, ← mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun e _ => by rw [← sum_mul, sum_wrap h, mul_comm (x ^ e.val)]

/-! ## The values of `κ` -/
theorem sum_selfAdjoint {x : Score} (h : x ^ 256 = -1) (κ : Fin 128 → ℤ) :
    valueAt (fun t => (selfAdjoint κ t : Score)) x = ∑ t : Fin 128, (if t = 0 then 1 else x ^ t.val + x⁻¹ ^ t.val) * κ t := by
  refine (Fin.sum_univ_add (a := 128) (b := 128) fun t => x ^ t.val • (selfAdjoint κ t : Score)).trans
    ((congrArg _ (Equiv.sum_comp (Equiv.neg (Fin 128)) _).symm).trans (sum_add_distrib.symm.trans (sum_congr rfl fun t _ => ?_)))
  have a : selfAdjoint κ (Fin.castAdd 128 t) = κ t := dif_pos t.2
  rw [a, Equiv.neg_apply, Fin.val_castAdd]
  split_ifs with d
  · subst d
    simp [selfAdjoint]
  · have t0 : t.val ≠ 0 := fun e => d (Fin.ext e)
    have ht := t.2
    have n : (Fin.natAdd 128 (-t)).val = 256 - t := by rw [Fin.val_natAdd, Fin.val_neg, if_neg d]; omega
    have b : selfAdjoint κ (Fin.natAdd 128 (-t)) = -κ t := by
      rw [selfAdjoint, dif_neg (by omega), dif_neg (by omega)]
      exact congrArg (-κ ·) (Fin.ext (by simp only [n]; omega))
    have e : x ^ (256 - t.val) = -x⁻¹ ^ t.val := by
      rw [pow_sub₀ _ (root_ne h) (by omega), h, inv_pow]; ring
    rw [b, n, e]; simp only [smul_eq_mul]; push_cast; ring
theorem hat_eq (κ : Fin 128 → ℤ) (j : Fin 128) : hat κ j = valueAt (fun t => (selfAdjoint κ t : Score)) (zeta j) :=
  sum_congr rfl fun _ _ => mul_comm ..
theorem hat_inv (κ : Fin 128 → ℤ) (j : Fin 128) : hat κ j = valueAt (fun t => (selfAdjoint κ t : Score)) (zeta j)⁻¹ := by
  simp only [hat_eq, sum_selfAdjoint (zeta_pow j), sum_selfAdjoint (inv_pow_half (zeta_pow j)), inv_inv, add_comm]
/-- The inner product of `κ c` with `f`, from the values at the roots. -/
theorem inner_eq (κ : Fin 128 → ℤ) (c : Chal) (f : Fin 256 → Score) : ∑ t, (polyMul (selfAdjoint κ) c t : ℤ) * f t = ∑ j : Fin 128, hat κ j * ((256 : Score)⁻¹ *
    (valueAt (fun k => (c k : Score)) (zeta j) * valueAt f (zeta j)⁻¹ + valueAt (fun k => (c k : Score)) (zeta j)⁻¹ * valueAt f (zeta j))) := by
  have n : (256 : Score) ≠ 0 := by exact_mod_cast small_ne (n := 256) (by norm_num) (by norm_num)
  have p := parseval (polyMul (fun t => (selfAdjoint κ t : Score)) fun k => (c k : Score)) f
  simp only [valueAt_mul (zeta_pow _), valueAt_mul (inv_pow_half (zeta_pow _)), ← hat_eq, ← hat_inv] at p
  have m (t) : ((polyMul (selfAdjoint κ) c t : ℤ) : Score) = _ := Argument.map_polyMul (Int.castRingHom Score) _ _ t
  simp only [m, eq_intCast]
  rw [← inv_mul_cancel_left₀ n (∑ t, _), ← p, mul_sum]
  exact sum_congr rfl fun _ _ => by ring
/-- The squared length of `κ c`. -/
theorem length_eq (κ : Fin 128 → ℤ) (c : Chal) : ((∑ t, polyMul (selfAdjoint κ) c t ^ 2 : ℤ) : Score) =
    ∑ j : Fin 128, valueAt (fun k => (c k : Score)) (zeta j) * valueAt (fun k => (c k : Score)) (zeta j)⁻¹ / 128 * hat κ j ^ 2 := by
  have n : (128 : Score) ≠ 0 := by exact_mod_cast small_ne (n := 128) (by norm_num) (by norm_num)
  have n' : (256 : Score) ≠ 0 := by exact_mod_cast small_ne (n := 256) (by norm_num) (by norm_num)
  have m : (fun t => ((polyMul (selfAdjoint κ) c t : ℤ) : Score)) = _ := funext (Argument.map_polyMul (Int.castRingHom Score) _ _)
  have p := inner_eq κ c fun t => (polyMul (selfAdjoint κ) c t : ℤ)
  simp only [m, eq_intCast, valueAt_mul (zeta_pow _), valueAt_mul (inv_pow_half (zeta_pow _)), ← hat_eq, ← hat_inv] at p
  simp only [Int.cast_sum, sq, Int.cast_mul, p]
  exact sum_congr rfl fun _ _ => by field_simp; ring
/-- The values at the roots fix a `κ` in range. -/
theorem hat_injective {κ κ' : Fin 128 → ℤ} (h : Short κ) (h' : Short κ') (e : hat κ = hat κ') : κ = κ' := funext fun t => by
  have p (k : Fin 128 → ℤ) := parseval (fun t => (selfAdjoint k t : Score)) (Pi.single (Fin.castAdd 128 t) 1)
  have a (k : Fin 128 → ℤ) : selfAdjoint k (Fin.castAdd 128 t) = k t := dif_pos t.2
  simp only [← hat_eq, ← hat_inv, Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true, a] at p
  replace p := mul_left_cancel₀ (by exact_mod_cast small_ne (n := 256) (by norm_num) (by norm_num)) ((p κ).symm.trans (by rw [e, p κ']))
  have b := abs_le.1 (h t); have b' := abs_le.1 (h' t)
  exact Argument.lift (by rw [Int.cast_sub, p, sub_self]) (by split_ifs at b b' <;> omega)

end Glaze.Game.Joined.Relation
