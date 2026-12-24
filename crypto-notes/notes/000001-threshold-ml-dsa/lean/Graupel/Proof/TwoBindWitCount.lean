import Graupel.Proof.TwoBindWitLists
noncomputable section
namespace Graupel.Reshare.ZeroRows
open Classical Finset Graupel.Reshare.Range Graupel.Proof.Bind
open Common (each each_apply)
open scoped ENNReal

theorem often {α : Type} (p : PMF α) {E : α → Prop} (h : chance p (fun x => ¬ E x) < 1 / 2) : 1 / 2 < chance p E := by
  by_contra n
  have one := (chance_eq_one p fun c _ => Classical.em (E c)).ge.trans (chance_or p E fun c => ¬ E c)
  exact (one.trans_lt (ENNReal.add_lt_add_of_le_of_lt (ne_top_of_le_ne_top (by simp) (chance_le_one _ _)) (not_lt.1 n) h)).ne
    (ENNReal.add_halves 1).symm
theorem fitsOften : FitsOften := by
  have a := rpow_lt_div 1 4 334 5 (e := -66.8) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)
  have b := (rare bound bound_le).trans (ENNReal.rpow_le_rpow_of_exponent_le (z := -66.8) (by norm_num) (by norm_num))
  refine often _ (lt_of_le_of_lt ((chance_mono _ (E' := fun c1 => ¬ Spread c1 ∨ Bad bound c1) fun c1 _ h => ?_).trans
    (chance_or ..)) ((ENNReal.add_lt_add (draws.trans_lt a) (b.trans_lt a)).trans_eq ?_))
  · by_contra n
    rw [not_or, not_not] at n
    exact h ⟨fits.parties, n.1, n.2, fits.short⟩
  · rw [← ENNReal.add_div, ENNReal.div_eq_div_iff (by simp) (by simp) (by simp) (by simp)]; norm_num
theorem halvesReached : HalvesReached := by
  obtain ⟨φ⟩ : Nonempty (Slot 0) := inferInstance
  refine ⟨le_trans ?_ (chance_mono _ (E := fun c1 => ∀ r, φ (c1 r) = 0) fun c1 _ h s => let ⟨r, hr⟩ := s 0 φ; hr (h r)),
    lt_of_lt_of_le ?_ (point_le _ (x := fun _ => 1) ⟨spread_one, bad_one⟩)⟩
  · have := (rpow_lt_div 1 (primes 0 ^ 3) 84 1 (e := -84) (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)).le
    rw [Nat.cast_one, Nat.cast_pow, one_div, ENNReal.inv_pow] at this
    rwa [halves, chance_each 3 _ fun _ c => φ c = 0, prod_const, slot_chance, card_univ, Fintype.card_fin]
  · rw [halves, each_apply, half_eq]; exact CanonicallyOrderedAdd.prod_pos.2 fun _ _ => unif_pos _

theorem close_pair {n B : ℕ} (hB : 0 < B) (h : (Q / B + 1) ^ n < Q) (c1 : Fin n → RQ)
    (spread : ∀ i (φ : Slot i), ∃ r, φ (c1 r) ≠ 0) : ∃ y : RQ, (∀ r, Proof.Bind.Small B (c1 r * y)) ∧ ∃ r, c1 r * y ≠ 0 := by
  obtain ⟨y, y', ne, same⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun (y : RQ) (k : Fin 15360) (r : Fin n) =>
    (⟨(coefs (c1 r * y) k).val / B, Nat.lt_succ_of_le (Nat.div_le_div_right (ZMod.val_lt _).le)⟩ : Fin (Q / B + 1))) (by
      simp only [card_RQ, Fintype.card_pi, prod_const, card_univ, Fintype.card_fin]
      exact (Nat.pow_lt_pow_iff_left (by decide)).2 h)
  refine ⟨y - y', fun r k => under_iff.2 ⟨(coefs (c1 r * y) k).val - (coefs (c1 r * y') k).val, ?_, ?_⟩,
    by_contra fun zero => ne (sub_eq_zero.1 (eq_zero_of_slots _ fun i φ => ?_))⟩
  · have e := congrArg Fin.val (congrFun (congrFun same k) r)
    simp only at e
    generalize (coefs (c1 r * y) k).val = a, (coefs (c1 r * y') k).val = b at e ⊢
    have c := Nat.div_add_mod a B
    have d := Nat.div_add_mod b B
    have c' := Nat.mod_lt a hB
    have d' := Nat.mod_lt b hB
    rw [e] at c
    generalize B * (b / B) = t at c d
    rw [abs_lt]; omega
  · rw [mul_sub, show coefs (c1 r * y - c1 r * y') k = _ from map_sub (coefAt k) ..]
    simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]; rfl
  · obtain ⟨r, hr⟩ := spread i φ
    have := congrArg φ (not_not.1 fun n => zero ⟨r, n⟩)
    rw [map_mul, map_zero] at this
    exact (mul_eq_zero.1 this).resolve_left hr
theorem twoRows : TwoRows := by
  unfold TwoRows
  intro bad
  have all (c1 : Fin 2 → RQ) (h) : bad c1 := close_pair (by norm_num) (by decide +kernel) c1 h
  refine ⟨all, often _ (lt_of_le_of_lt (le_trans (chance_mono _ (E' := fun c1 => ∃ (i : Fin 6) (φ : Slot i), ∀ r, φ (c1 r) = 0)
    fun c1 _ h => by simpa only [not_forall, not_exists, not_not] using mt (all c1) h) ((chance_exists _ _).trans
      ((sum_le_sum fun i _ => (chance_exists_le _ _ ((primes i : ℝ≥0∞)⁻¹ ^ 2) fun φ => ?_).trans (by rw [card_slot])).trans ?_)))
    (by simpa using rpow_lt_div 1 2 2 1 (e := -2) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)))⟩
  · exact each_earlier half _ 2 (fun _ _ c => φ c = 0) (fun _ _ _ _ => rfl) fun _ _ => (slot_chance i φ _).le
  rw [← mul_sum]
  refine (mul_le_mul_right (sum_inv_le 2 1 (10 ^ 6) (by norm_num) (by decide +kernel)) _).trans (le_trans (le_of_eq ?_)
    (div_le_rpow (15360 * 1) (10 ^ 6) 2 1 (e := -2) (by norm_num) (by norm_num) (by norm_num) (by decide +kernel)))
  rw [← mul_div_assoc]; norm_cast
theorem largerBound : LargerBound := close_pair (by norm_num) (by decide +kernel)

theorem smallerInner : SmallerInner := by
  refine ⟨fun _ _ => 340, fun _ _ => -128, fun _ => Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩, fun _ _ => by norm_num, ?_⟩
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  · refine (rpow_lt_nat 2005401600 309 10 (by norm_num) (by norm_num) (by decide +kernel)).trans_eq ?_
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
theorem missesMet : MissesMet := by
  refine ⟨fun k => if k.val % 256 < 16 then 1 else 0, fun k hk => if_neg (by omega), fun k hk => if_pos hk, fun n => ?_⟩
  obtain ⟨u, hu⟩ := RingOk.element_bijective.2 (RingOk.element (fun k => if k.val % 256 < 16 then 1 else 0) * RingOk.X ^ (16 * n))
  refine ⟨u, fun zero => ?_, hu⟩
  rw [zero, elt_zero, eq_comm, mul_eq_zero, or_iff_left (pow_ne_zero _ (RingOk.X_prim.ne_zero (by norm_num))), ← elt_zero] at hu
  simpa using congrFun (RingOk.element_bijective.1 hu) 0
theorem highLane : HighTerm := by
  refine ⟨Pi.single 16 1, (-1 : ℤ) • Pi.single 0 1, fun k hk => Pi.single_eq_of_ne (by rintro rfl; simp at hk) _, ?_, by simp⟩
  rw [RingOk.element_smul, elt_single, elt_single, show RingOk.basis 16 = RingOk.X ^ 16 * RingOk.basis 0 by simp [RingOk.basis, mul_assoc]]
  push_cast
  linear_combination -RingOk.basis 0 * RingOk.X_half
theorem otherPowers : OtherPowers := by
  have low : Low (Pi.single 0 1) := fun k hk => Pi.single_eq_of_ne (by rintro rfl; simp at hk) _
  intro n hn
  obtain rfl | rfl : n = 0 ∨ n = 16 := by simpa using hn
  · exact ⟨_, Pi.single 0 1, low, by simp, by simp⟩
  · refine ⟨_, (-1 : ℤ) • Pi.single 0 1, low, ?_, by simp⟩
    rw [RingOk.element_smul, RingOk.X_half]; push_cast; ring
end Graupel.Reshare.ZeroRows
