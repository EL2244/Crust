import Graupel.Proof.TwoBindWitBase
open Common Graupel.Proof.Bind
noncomputable section
namespace Graupel.Reshare.ZeroRows
open Classical Finset Polynomial Graupel.Reshare.Range Graupel.Proof.Bind
open Common (each)
open scoped ENNReal

theorem bound_lt_one : (2 : ℝ≥0∞) ^ (-233.5 : ℝ) < 1 := by
  simpa using rpow_lt_div 1 1 467 2 (e := -233.5) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
theorem listsMet : ListsMet := by
  refine ⟨fits, fun r h => ?_, norm_errors, bound_lt_one, fun S2 => ⟨shares_line _ _ _, fun h => first_ne ?_,
    chance_eq_one _ fun _ hs => tested_true S2 hs⟩⟩
  · obtain ⟨i, hi⟩ := (by decide +kernel : ∀ r, ∃ i, primes i ∣ four r) r
    obtain ⟨φ⟩ : Nonempty (Slot i) := inferInstance
    exact (isUnit_iff_slots _).1 h i φ ((slot_nat i φ _).2 hi)
  · simp only [line] at h; push_cast at h; linear_combination -h

theorem first_place : chance (vectors 46080) (fun rho => ∀ l, rho l 0 = 0) = 2 ^ (-320 : ℝ) := by
  have one : chance (weights 46080) (fun v => v 0 = 0) = 1 / 256 := by
    rw [chance_eq, weights, mean_each_update _ 0]
    simp only [Function.update_self, mean_const]
    rw [← chance_eq Range.weight (· = 0), chance_point (by norm_num)]
  rw [vectors, chance_each 40 _ fun _ (v : Fin 46080 → ℤ) => v 0 = 0, prod_const, one, card_univ, Fintype.card_fin, bytes_eq]
theorem inner_lone {rho : Fin 46080 → ℤ} (h : rho 0 = 0) : Range.inner rho (joined fun r => split r * lone) = 0 := by
  refine sum_eq_zero fun k _ => ?_
  by_cases k0 : k = 0
  · rw [k0, h, Int.cast_zero, zero_mul]
  have k1 : k.val ≠ 0 := fun e => k0 (Fin.ext e)
  rw [joined]
  by_cases r0 : k.val / 15360 = 0
  · rw [split_lone, coefs_mul, coefs_first, if_neg fun e => by have := congrArg Fin.val e; simp only at this; omega,
      mul_zero, mul_zero]
  · rw [split_lone_zero fun e => r0 (congrArg Fin.val e), coefs_zero, Pi.zero_apply, mul_zero]
theorem listsReached : ListsReached := fun S2 => by
  rw [← first_place]
  refine ⟨chance_mono _ fun rho hs h => ⟨tested_shift (tested_true S2 hs) fun i _ l => ?_, not_line lone_ne⟩,
    chance_mono _ fun rho hs h => ⟨tested_shift (tested_true S2 hs) fun i _ l => ?_, not_off lone_ne⟩⟩
  · rw [show line (S2 + lone) i - line S2 i = lone by simp only [line]; ring]; exact inner_lone (h l)
  · rw [off, add_sub_cancel_left]; split_ifs
    exacts [inner_lone (h l), inner_zero _ fun _ => mul_zero _]

theorem noRange : NoRange := by
  have one (S2) : chance (vectors 46080) (Fooled (fun _ => True) parties S2 split errors (line (S2 + first)) blinds) = 1 :=
    chance_eq_one _ fun _ _ => ⟨tested_line fun _ => trivial, not_line first_ne⟩
  exact ⟨one, fun h => bound_lt_one.not_ge ((one 0).ge.trans (h 2 parties 0 split errors _ blinds fits))⟩
theorem noFurther : PartyLeftOut := fun S2 => chance_eq_one _ fun rho hs =>
  ⟨tested_shift (tested_true S2 hs) fun i hi l => inner_zero _ fun r => by
    rw [off, if_neg (by rintro rfl; exact absurd hi (by decide)), add_zero, sub_self, mul_zero], not_off first_ne⟩
theorem noSpread : NoSpread := by
  unfold NoSpread
  intro c1
  have zero (r) : c1 r * lone = 0 := by
    fin_cases r
    exacts [split_lone_zero (r := 1) (by decide), split_lone_zero (r := 1) (by decide), split_lone_zero (r := 2) (by decide)]
  refine ⟨fun h => lone_ne (further c1 lone h zero), not_bad fun r => by fin_cases r; exacts [⟨1, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩],
    ⟨lone_ne, zero⟩, fun S2 => chance_eq_one _ fun rho hs =>
      ⟨tested_shift (tested_true S2 hs) fun i _ l => inner_zero _ fun r => ?_, not_line lone_ne⟩⟩
  rw [show line (S2 + lone) i - line S2 i = lone by simp only [line]; ring, zero]
theorem small_first : Proof.Bind.Small bound first := Proof.Bind.small_iff.2 ⟨Pi.single 0 1, fun k => by
  rw [Pi.single_apply]; split_ifs <;> norm_num, rfl⟩
theorem spread_one : Spread fun _ => 1 := fun _ φ => ⟨0, by rw [map_one]; exact one_ne_zero⟩
theorem bad_one : Bad bound fun _ => 1 := ⟨first, fun _ => by rw [one_mul]; exact small_first, 0, by rw [one_mul]; exact first_ne⟩
theorem plus_le (r : Fin 3) (k : Fin 15360) : |(errors r + Pi.single 0 1 : Coefficients) k| ≤ 2 ^ 20 := by
  have := errors_le r k
  rw [Pi.add_apply, Pi.single_apply]
  split_ifs <;> rw [abs_le] at this ⊢ <;> omega
theorem noGood : NoGood := ⟨spread_one, bad_one, fun S2 => chance_eq_one _ fun rho hs =>
  ⟨tested_small hs _ plus_le fun r => by rw [red_add, ← first]; ring, not_line first_ne⟩⟩
theorem noShort : NoShort := by
  refine ⟨fun r => lt_of_lt_of_le ?_ (abs_le_norm _ 0), fun S2 => chance_eq_one _ fun rho hs =>
    ⟨tested_small hs errors (fun r k => (errors_le r k).trans (by norm_num)) fun r => ?_, not_line first_ne⟩⟩
  · have : 84400 < four r := (by decide +kernel : ∀ r, 84400 < four r) r
    have : (42200 : ℤ) < |(errors r - Pi.single 0 (four r : ℤ) : Coefficients) 0| := by
      simp only [errors, Pi.sub_apply, Pi.single_eq_same, lt_abs]; omega
    exact_mod_cast this
  · simp only
    rw [red_sub, show (Pi.single 0 (four r : ℤ) : Coefficients) = (four r : ℤ) • Pi.single 0 1 by rw [← Pi.single_smul, smul_eq_mul, mul_one],
      red_smul, ← first, split, Int.cast_natCast]
    ring

theorem inner_shared (rho : Fin 15360 → ℤ) (x : Fin 3 → RQ) :
    Range.inner (fun k : Fin 46080 => rho ⟨k % 15360, by omega⟩) (joined x) = Range.inner rho (coefs (∑ r, x r)) := by
  have sum (k) : coefs (∑ r, x r) k = ∑ r, coefs (x r) k := map_sum (coefAt k) ..
  simp only [Range.inner, sum, mul_sum]
  rw [sum_comm, ← Fintype.sum_prod_type', ← (finProdFinEquiv (m := 3) (n := 15360)).sum_comp]
  refine sum_congr rfl fun ⟨r, k⟩ _ => ?_
  have v : (finProdFinEquiv (m := 3) (n := 15360) (r, k)).val = k.val + 15360 * r.val := rfl
  have a : (⟨(finProdFinEquiv (m := 3) (n := 15360) (r, k)).val / 15360, by omega⟩ : Fin 3) = r := Fin.ext (by simp only [v]; omega)
  have b : (⟨(finProdFinEquiv (m := 3) (n := 15360) (r, k)).val % 15360, by omega⟩ : Fin 15360) = k :=
    Fin.ext (by simp only [v]; omega)
  rw [joined, a, b]
theorem sharedWeights : SharedWeights := by
  have unit : IsUnit (∑ r, split r) := (isUnit_iff_slots _).2 fun i φ h => by
    simp only [split, ← Nat.cast_sum] at h
    exact (by decide +kernel : ∀ i, ¬ primes i ∣ ∑ r, four r) i ((slot_nat i φ _).1 h)
  obtain ⟨u, hu⟩ := unit.exists_right_inv
  refine ⟨u * first, by rw [← mul_assoc, hu, one_mul], fun S2 => chance_eq_one _ fun rho hs => ⟨tested_line fun l => ?_, not_line fun e => first_ne ?_⟩⟩
  · have := ranged_of (rho := fun k => rho l ⟨k % 15360, by omega⟩) (fun _ => in_range hs l _)
      (v := ![errors 0 + Pi.single 0 1, errors 1, errors 2]) fun r k => by
        fin_cases r
        exacts [plus_le 0 k, (errors_le 1 k).trans (by norm_num), (errors_le 2 k).trans (by norm_num)]
    rw [inner_shared] at this ⊢
    convert this using 4
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, red_add, ← first.eq_1] at hu ⊢
    linear_combination first * hu
  · rw [← one_mul first, ← hu, mul_assoc, e, mul_zero]
theorem rowLeftOut : RowLeftOut := fun S2 => chance_eq_one _ fun rho hs => by
  refine ⟨tested_shift (F := line S2) (tested_line fun l => ?_) fun i _ l => ?_, not_line lone_ne⟩
  · rw [show (fun r => -split r * S2 + ringElement (errors r) + split r * S2) = fun r => ringElement (errors r) from funext fun _ => by ring]
    refine ranged_of (fun k => ?_) fun r k => (errors_le r k).trans (by norm_num)
    split_ifs
    exacts [by norm_num, in_range hs l k]
  · rw [show line (S2 + lone) i - line S2 i = lone by simp only [line]; ring]; exact inner_lone (if_pos (by decide))
theorem late : Late := fun S2 => by
  refine ⟨chance_eq_one _ fun rho _ => ⟨fun i l => -Range.inner (rho l) (joined fun r =>
    -split r * S2 + ringElement (errors r) + split r * line (S2 + first) i), fun l => ⟨0, under_zero (by norm_num), 0, by simp, by simp,
      fun i _ => by simp⟩, not_line first_ne⟩, chance_eq_one _ fun rho hs => ?_⟩
  obtain ⟨y, y', ne, same⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun y : RQ => fun l => Range.inner (rho l) (joined fun r => split r * y)) (by
      rw [card_RQ, Fintype.card_pi, prod_const, ZMod.card, card_univ, Fintype.card_fin]
      exact pow_lt_pow_right₀ (by decide +kernel) (by decide))
  refine ⟨y - y', tested_shift (tested_true S2 hs) fun i _ l => ?_, not_line (sub_ne_zero.2 ne)⟩
  rw [show (fun r => split r * (line (S2 + (y - y')) i - line S2 i)) = fun r => split r * y - split r * y' from
    funext fun r => by simp only [line]; ring, inner_less, sub_eq_zero]
  exact congrFun same l
end Graupel.Reshare.ZeroRows
