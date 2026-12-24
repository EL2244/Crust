import Rime.Mldsa87.Proof.HashBytes.Reset
noncomputable section
set_option exponentiation.threshold 700
namespace Rime.Mldsa87.Streamed
open Finset Function Shared.Games Common
open scoped ENNReal
theorem weight_list (t : ℕ) (l : Bytes) : (l.map fun v => if v.val < t then 1 else 4).prod =
    4 ^ (l.length - (l.filter (·.val < t)).length) := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    have := List.length_filter_le (fun v : Fin 256 => decide (v.val < t)) l
    by_cases h : v.val < t
    · simp [h, ih]
    · simp only [List.map_cons, List.prod_cons, h, if_false, ih, List.length_cons, decide_false, Bool.false_eq_true,
        not_false_eq_true, List.filter_cons_of_neg]
      rw [← pow_succ']; congr 1; omega
theorem weight_one {t : ℕ} (h : 251 ≤ t) : ∑ v : Fin 256, (if v.val < t then 1 else 4) ≤ 271 := by
  refine (sum_le_sum (g := fun v : Fin 256 => if v.val < 251 then 1 else 4) fun v _ => ?_).trans (by decide +kernel)
  split_ifs <;> omega
theorem short_count {t n a c : ℕ} (h : 251 ≤ t) (e : n = a + c) :
    #{o : B n | (o.bytes.filter (·.val < t)).length < a} * 4 ^ (c + 1) ≤ 271 ^ n := by
  have s : ∑ o : B n, ∏ i, (if (o i).val < t then 1 else 4) = (∑ v : Fin 256, if v.val < t then 1 else 4) ^ n := by
    rw [← Fin.prod_const, prod_univ_sum, Fintype.piFinset_univ]
  refine le_trans ?_ (s.le.trans (Nat.pow_le_pow_left (weight_one h) n))
  rw [← smul_eq_mul, ← sum_const]
  refine (sum_le_sum fun o ho => ?_).trans (sum_le_sum_of_subset (filter_subset _ _))
  have w := weight_list t o.bytes
  rw [B.bytes, List.map_ofFn, List.prod_ofFn] at w
  refine le_trans (Nat.pow_le_pow_right (by norm_num) ?_) w.ge
  have := (mem_filter.1 ho).2
  simp only [B.bytes, List.length_ofFn] at this ⊢
  omega
theorem pow_step {A C X Y n m : ℕ} (h : A ≤ C) (l : n ≤ m) (base : A ^ n * X ≤ C ^ n * Y) : A ^ m * X ≤ C ^ m * Y := by
  induction m, l using Nat.le_induction with
  | base => exact base
  | succ m _ ih => rw [pow_succ, pow_succ, mul_right_comm, mul_right_comm (C ^ m)]; exact Nat.mul_le_mul ih h
theorem moment_le {m : ℕ} (h : 24 ≤ m) : 271 ^ (280 * m) * 2 ^ 600 ≤ 256 ^ (280 * m) * 4 ^ (24 * m + 1) := by
  rw [pow_succ 4, pow_mul, pow_mul, pow_mul, ← mul_assoc, ← mul_pow]
  exact pow_step (by decide +kernel) h (by decide +kernel)
theorem mass_le {c t k : ℕ} (ht : t ≠ 0) (h : c * 2 ^ k ≤ t) : (c : ℝ≥0∞) / t ≤ .ofReal (1 / 2 ^ k) := by
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat,
    ENNReal.div_le_iff (by exact_mod_cast ht) (by simp), one_div, mul_comm, ← div_eq_mul_inv,
    ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by simp))]
  exact_mod_cast h
theorem card_bytes (n : ℕ) : Fintype.card (B n) = 256 ^ n := by simp
theorem digits_rare {ρ : Row} (h : Bases ρ) :
    (unif (B (280 * ρ.m))).toOuterMeasure {o | (kept o).length < 256 * ρ.m} ≤ .ofReal (1 / 2 ^ 600) := by
  rw [unif_mass, card_bytes]
  refine mass_le (by positivity) (Nat.le_of_mul_le_mul_right ?_ (show 0 < 4 ^ (24 * ρ.m + 1) by positivity))
  have a := short_count (n := 280 * ρ.m) (a := 256 * ρ.m) (c := 24 * ρ.m) h.2.1 (by omega)
  rw [mul_right_comm]
  exact (Nat.mul_le_mul_right _ a).trans (moment_le h.2.2)
theorem one_column : 256 ^ 255 ≤ #{o : B 280 | (o.bytes.filter (·.val < 255)).length < 256} := by
  let f (x : B 255) : B 280 := fun i => (List.replicate 25 255 ++ x.bytes).getD i 0
  have b (x : B 255) : (f x).bytes = List.replicate 25 255 ++ x.bytes := bytes_getD (by simp [bytes_len])
  rw [← card_bytes, ← card_univ]
  refine card_le_card_of_injOn f (fun x _ => ?_) fun x _ y _ e => ?_
  · simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, b, List.filter_append, List.length_append]
    have := List.length_filter_le (fun v : Fin 256 => decide (v.val < 255)) x.bytes
    rw [bytes_len] at this
    have z : ((List.replicate 25 (255 : Fin 256)).filter (·.val < 255)).length = 0 := by decide
    omega
  · have := congrArg B.bytes e
    rw [b, b] at this
    exact List.ofFn_injective (List.append_cancel_left this)
theorem columns_needed (ρ : Row) (h : ρ.bases = [3]) :
    .ofReal (1 / 2 ^ 600) < (unif (B (280 * ρ.m))).toOuterMeasure {o | (kept o).length < 256 * ρ.m} := by
  have t : top ρ = 255 := by rw [top, h]; rfl
  have m : ρ.m = 1 := by rw [Row.m, h]; rfl
  simp only [kept, t]
  rw [m, unif_mass, card_bytes]
  refine lt_of_lt_of_le ?_ (ENNReal.div_le_div_right (Nat.cast_le.2 one_column) _)
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat,
    ENNReal.lt_div_iff_mul_lt (.inl (by simp)) (.inl (by simp)), one_div, mul_comm, ← div_eq_mul_inv,
    ENNReal.div_lt_iff (.inl (by simp)) (.inl (by simp))]
  exact_mod_cast (by decide +kernel : 256 ^ (280 * 1) < 256 ^ 255 * 2 ^ 600)
end Rime.Mldsa87.Streamed
