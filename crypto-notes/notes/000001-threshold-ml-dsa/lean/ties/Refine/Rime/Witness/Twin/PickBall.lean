import Refine.Rime.Witness.Twin.PickCheck
import Common.Tools.Challenge
import Fips204.Statement.Model
/-! # Digits, the challenge and the filter -/
namespace RimeTwin.Pick
open Common Finset Function Fips204.Twin ShortLived.Packed
open Fips204 (integerToBytes real)
open Rime (admissible times conj)

theorem dig_below (w N i : ℕ) : dig w N i < 2 ^ w := by rw [dig_eq]; exact Nat.mod_lt _ (by positivity)
theorem dig_testBit (w N i z : ℕ) : (dig w N i).testBit z = (decide (z < w) && N.testBit (z + w * i)) := by
  rw [dig_eq, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
theorem dig_made {w n p : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i < 2 ^ w) (hp : p < n) : dig w (mk w f n) p = f p := by
  rw [dig_eq, mk_eq, Fips204.joined_digit h hp]
theorem dig_put {w v : ℕ} (hv : v < 2 ^ w) (N j k : ℕ) : dig w (put w N j v) k = if k = j then v else dig w N k := by
  refine Nat.eq_of_testBit_eq fun z => ?_
  have high {x : ℕ} (h : w ≤ x) : v.testBit x = false := Nat.testBit_lt_two_pow (hv.trans_le (Nat.pow_le_pow_right two_pos h))
  rw [dig_testBit, show put w N j v = N ^^^ ((dig w N j ^^^ v) <<< (w * j)) from rfl, Nat.testBit_xor, Nat.testBit_shiftLeft,
    Nat.testBit_xor, dig_testBit]
  by_cases c : z < w
  swap
  · split_ifs
    · simp [c, high (not_lt.1 c)]
    · simp [c, dig_testBit]
  rcases lt_trichotomy k j with h | rfl | h
  · have := Nat.mul_le_mul_left w (show k + 1 ≤ j from h)
    rw [if_neg h.ne, dig_testBit, decide_eq_false (show ¬ z + w * k ≥ w * j by rw [mul_add] at this; omega)]; simp
  · simp [c]
  · have := Nat.mul_le_mul_left w (show j + 1 ≤ k from h)
    rw [mul_add] at this
    rw [if_neg h.ne', dig_testBit, high (show w ≤ z + w * k - w * j by omega), decide_eq_false (show ¬ z + w * k - w * j < w by omega)]; simp

/-! ## SampleInBall -/
theorem shuffle_spec (o : Out) (l : Bytes) (c : ℕ → ℤ) (i C : ℕ) (h : ∀ k < 256, c k = (dig 2 C k : ℤ) - 1) :
    ∀ k < 256, (l.foldl (Negacyclic.ballStep o) (c, i)).1 k = (dig 2 (shuffle (List.ofFn o) l C i) k : ℤ) - 1 := by
  induction l generalizing c i C with
  | nil => exact h
  | cons b l ih =>
    have e : shuffle (List.ofFn o) (b :: l) C i = if i < 256 ∧ b.val ≤ i then shuffle (List.ofFn o) l (put 2 (put 2 C i (dig 2 C b)) b
        (if (((List.ofFn o).getD ((i - 207) / 8) 0).val.testBit ((i - 207) % 8)) then 0 else 2)) (i + 1) else shuffle (List.ofFn o) l C i := by
      simp only [shuffle, now_eq, Bool.cond_eq_ite, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq]
    rw [e, List.foldl_cons, Negacyclic.ballStep]
    by_cases a : i < 256 ∧ b.val ≤ i
    swap; · rw [if_neg a, if_neg a]; exact ih _ _ _ h
    rw [if_pos a, if_pos a]
    refine ih _ _ _ fun k hk => ?_
    have lt : (i - 207) / 8 < 256 := by omega
    have g : (List.ofFn o).getD ((i - 207) / 8) 0 = o (.ofNat _ ((i - 207) / 8)) := by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact lt), List.getElem_ofFn]
      exact congrArg o (Fin.ext (Nat.mod_eq_of_lt lt).symm)
    rw [g, dig_put (by split_ifs <;> decide), dig_put (dig_below ..), update_apply, update_apply]
    split_ifs <;> first | rfl | exact h _ b.isLt | exact h _ hk
theorem ballN_spec (ct : Bytes) : sampleInBall (real.out ct) = ballOf (ballN ct) := funext fun k => by
  rw [Negacyclic.sampleInBall_eq, Negacyclic.ball, ballN, Fips204.Twin.hash_eq]
  exact shuffle_spec _ _ _ _ _ (fun k hk => by rw [dig_made (fun _ _ => by decide) hk]; rfl) k k.isLt

/-! ## The filter -/
theorem wide16 : 0 < 65536 ∧ 65536 ≤ 2 ^ 23 := by decide
theorem has_straight (C : ℕ) : Has 65536 (straight C) fun k => ballOf C k := has_poly wide16 fun k => by
  rw [ballOf, Nat.add_eq]; push_cast
  rw [show (65535 : ZMod 65536) = -1 by decide, sub_eq_add_neg]
theorem has_mirrored (C : ℕ) : Has 65536 (mirrored C) fun k => conj (ballOf C) k := has_poly wide16 fun k => by
  simp only [conj, ballOf, Bool.cond_eq_ite, Nat.beq_eq, Nat.add_eq, Nat.sub_eq, Fin.ext_iff, Fin.val_zero]
  split_ifs with z
  · push_cast
    rw [show (65535 : ZMod 65536) = -1 by decide, sub_eq_add_neg]
  · have := k.isLt
    have := dig_below 2 C (256 - k)
    rw [Fin.val_neg', Nat.mod_eq_of_lt (by omega), Nat.cast_sub (by omega)]; push_cast
    rw [show (65537 : ZMod 65536) = 1 by decide]; ring
theorem ball_small (C : ℕ) (k) : |ballOf C k| ≤ 2 := by
  have := dig_below 2 C k
  rw [ballOf, abs_le]; omega
theorem squareN_eq {z : ℤ} (h : |z| ≤ 1024) : (squareN (z : ZMod 65536).val : ℤ) = z ^ 2 := by
  have e : ((z : ZMod 65536).val : ℤ) = z % 65536 := ZMod.val_intCast z
  generalize (z : ZMod 65536).val = x at e
  rw [abs_le] at h
  simp only [squareN, now_eq, Bool.cond_eq_ite, Nat.blt_eq, Nat.mul_eq, Nat.sub_eq, Nat.cast_mul]
  split_ifs
  · rw [show (x : ℤ) = z by omega, sq]
  · rw [show ((65536 - x : ℕ) : ℤ) = -z by omega]; ring
theorem passes_eq (C : ℕ) : passes C = true ↔ admissible (ballOf C) = true := by
  have small (m) : |times (ballOf C) (conj (ballOf C)) m| ≤ 1024 := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2 * 2) fun e _ => ?_).trans (by simp))
    rw [abs_mul]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (by norm_num)
    · split_ifs; exacts [ball_small .., (abs_neg _).trans_le (ball_small ..)]
    · rw [conj]; split_ifs; exacts [ball_small .., (abs_neg _).trans_le (ball_small ..)]
  have prod := ((has_straight C).mul (has_mirrored C)).fold wide16 (by norm_num)
  have third : ((sumN 127 fun k => squareN (dig 64 (fold 65536 (straight C * mirrored C)) (Nat.succ k)) : ℕ) : ℤ) =
      ∑ m : Fin 256 with 1 ≤ m.val ∧ m.val ≤ 127, times (ballOf C) (conj (ballOf C)) m ^ 2 := by
    rw [sumN_eq, Nat.cast_sum]
    refine sum_bij' (fun k hk => (⟨k + 1, by have := mem_range.1 hk; omega⟩ : Fin 256)) (fun m _ => m.val - 1) (fun k hk => ?_) (fun m hm => ?_)
      (fun _ _ => rfl) (fun m hm => Fin.ext ?_) fun k hk => ?_
    · have := mem_range.1 hk; simp only [mem_filter, mem_univ, true_and]; omega
    · have := (mem_filter.1 hm).2; rw [mem_range]; omega
    · have := (mem_filter.1 hm).2; dsimp only; omega
    · rw [← squareN_eq (small _)]
      refine congrArg (fun x => (squareN x : ℤ)) ((prod.dig ⟨k + 1, by have := mem_range.1 hk; omega⟩).trans (congrArg ZMod.val ?_))
      simp only [times, Int.cast_sum, Int.cast_mul, apply_ite (Int.cast : ℤ → ZMod 65536), Int.cast_neg]
  have second : (sumN 256 fun k => cond (Nat.beq (dig 2 C k) 1) 0 1) = #{k | ballOf C k ≠ 0} := by
    rw [sumN_eq, sum_range, card_filter]
    refine sum_congr rfl fun k _ => ?_
    rw [Bool.cond_eq_ite, eq_comm, ← ite_not]
    exact if_congr (by simp only [Nat.beq_eq, ballOf]; omega) rfl rfl
  rw [passes, admissible, now_eq]
  simp only [Bool.and_eq_true, decide_eq_true_eq, allN_iff, Nat.ble_eq, Nat.beq_eq, second, ← third]
  refine and_congr (and_congr_left' ⟨fun h k => ?_, fun h k hk => ?_⟩) (by omega)
  · have := h k k.isLt; rw [ballOf, abs_le]; omega
  · have := h ⟨k, hk⟩; rw [ballOf, abs_le] at this; dsimp only at this; omega
end RimeTwin.Pick
