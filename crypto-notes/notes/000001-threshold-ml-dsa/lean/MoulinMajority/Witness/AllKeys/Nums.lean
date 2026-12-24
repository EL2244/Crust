import MoulinMajority.Witness.AllKeys.Claims
noncomputable section
namespace MoulinMajority.AllKeys.Witness

theorem theta_le (n : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h : x ≤ 1 / 2 ^ (4 * n)) : x ^ (511 / 512 : ℝ) ≤ 1 / 2 ^ (3 * n) := by
  have b0 : (0 : ℝ) < 1 / 2 ^ (4 * n) := by positivity
  have b1 : (1 / 2 ^ (4 * n) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have e : (1 / 2 ^ (4 * n) : ℝ) = (1 / 2 ^ n) ^ 4 := by ring
  calc x ^ (511 / 512 : ℝ) ≤ (1 / 2 ^ (4 * n) : ℝ) ^ (511 / 512 : ℝ) := Real.rpow_le_rpow h0 h (by norm_num)
    _ ≤ (1 / 2 ^ (4 * n) : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_ge b0 b1 (by norm_num)
    _ = 1 / 2 ^ (3 * n) := by
      rw [e, ← Real.rpow_natCast_mul (by positivity), show ((4 : ℕ) : ℝ) * (3 / 4) = ((3 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
      ring
theorem exp_pow (y : ℝ) (hy : 0 ≤ y) (n : ℕ) : (1 + y) ^ n ≤ Real.exp (n * y) := by
  rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp y]) n

theorem compounds : Compounds := fun C => by
  have x0 : (0 : ℝ) < 1 / 2 ^ 256 := by positivity
  have x1 : (1 / 2 ^ 256 : ℝ) ≤ 1 := by norm_num
  refine ⟨fun hb ho => ?_, fun hb ho => ?_⟩
  · have hN : min C.blocks C.opens = 2 ^ 60 := by
      rw [hb, ho]; exact min_eq_right (Nat.pow_le_pow_right (by norm_num) (by norm_num))
    show ((1 + 1 / 2 ^ 63 : ℝ) ^ min C.blocks C.opens * (1 + 1 / 2 ^ 60 : ℝ) ^ C.opens) ^ (1 / 512 : ℝ) *
      (1 / 2 ^ 256 : ℝ) ^ (511 / 512 : ℝ) + ((min C.blocks C.opens : ℕ) : ℝ) * (1 / 2 ^ 199) < 1 / 2 ^ 138
    rw [hN, ho]
    have a : (1 + 1 / 2 ^ 63 : ℝ) ^ (2 ^ 60 : ℕ) * (1 + 1 / 2 ^ 60 : ℝ) ^ (2 ^ 60 : ℕ) ≤ 8 := by
      refine (mul_le_mul (exp_pow _ (by positivity) _) (exp_pow _ (by positivity) _) (by positivity) (by positivity)).trans ?_
      rw [← Real.exp_add]
      have s : ((2 ^ 60 : ℕ) : ℝ) * (1 / 2 ^ 63) + ((2 ^ 60 : ℕ) : ℝ) * (1 / 2 ^ 60) ≤ 1 + 1 := by norm_num
      refine (Real.exp_le_exp.2 s).trans ?_
      rw [Real.exp_add]
      nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
    have a1 : 1 ≤ (1 + 1 / 2 ^ 63 : ℝ) ^ (2 ^ 60 : ℕ) * (1 + 1 / 2 ^ 60 : ℝ) ^ (2 ^ 60 : ℕ) :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
    have r : ((1 + 1 / 2 ^ 63 : ℝ) ^ (2 ^ 60 : ℕ) * (1 + 1 / 2 ^ 60 : ℝ) ^ (2 ^ 60 : ℕ)) ^ (1 / 512 : ℝ) ≤ 8 :=
      (Real.rpow_le_rpow_of_exponent_le a1 (by norm_num : (1 / 512 : ℝ) ≤ 1)).trans (by rw [Real.rpow_one]; exact a)
    have t := theta_le 64 x0.le (by norm_num)
    calc _ ≤ 8 * (1 / 2 ^ (3 * 64) : ℝ) + ((2 ^ 60 : ℕ) : ℝ) * (1 / 2 ^ 199) :=
          add_le_add (mul_le_mul r t (by positivity) (by norm_num)) le_rfl
      _ < 1 / 2 ^ 138 := by norm_num
  · have hN : min C.blocks C.opens = 2 ^ 83 := by
      rw [hb, ho]; norm_num
    show 1 < ((1 + 1 / 2 ^ 63 : ℝ) ^ min C.blocks C.opens * (1 + 1 / 2 ^ 60 : ℝ) ^ C.opens) ^ (1 / 512 : ℝ) *
      (1 / 2 ^ 256 : ℝ) ^ (511 / 512 : ℝ) + ((min C.blocks C.opens : ℕ) : ℝ) * (1 / 2 ^ 199)
    rw [hN, ho]
    have two : (2 : ℝ) ≤ (1 + 1 / 2 ^ 60 : ℝ) ^ (2 ^ 60 : ℕ) := by
      have := one_add_mul_le_pow (a := (1 / 2 ^ 60 : ℝ)) (by norm_num) (2 ^ 60)
      calc (2 : ℝ) = 1 + ((2 ^ 60 : ℕ) : ℝ) * (1 / 2 ^ 60) := by norm_num
        _ ≤ _ := this
    have big : ((2 : ℝ) ^ (2 ^ 14 : ℕ)) ^ (512 : ℕ) ≤ (1 + 1 / 2 ^ 60 : ℝ) ^ (2 ^ 60 * 2 ^ 23 : ℕ) := by
      rw [← pow_mul, pow_mul (1 + 1 / 2 ^ 60 : ℝ), show 2 ^ 14 * 512 = 2 ^ 23 by norm_num]
      exact pow_le_pow_left₀ (by norm_num) two _
    have A : ((2 : ℝ) ^ (2 ^ 14 : ℕ)) ^ (512 : ℕ) ≤ (1 + 1 / 2 ^ 63 : ℝ) ^ (2 ^ 83 : ℕ) * (1 + 1 / 2 ^ 60 : ℝ) ^ (2 ^ 60 * 2 ^ 23 : ℕ) :=
      big.trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num)))
    have hA : (2 : ℝ) ^ (2 ^ 14 : ℕ) ≤ ((1 + 1 / 2 ^ 63 : ℝ) ^ (2 ^ 83 : ℕ) * (1 + 1 / 2 ^ 60 : ℝ) ^ (2 ^ 60 * 2 ^ 23 : ℕ)) ^ (1 / 512 : ℝ) := by
      have e := Real.pow_rpow_inv_natCast (x := (2 : ℝ) ^ (2 ^ 14 : ℕ)) (by positivity) (by norm_num : (512 : ℕ) ≠ 0)
      rw [show (1 / 512 : ℝ) = ((512 : ℕ) : ℝ)⁻¹ by norm_num]
      exact e.symm.le.trans (Real.rpow_le_rpow (by positivity) A (by norm_num))
    have hx : (1 / 2 ^ 256 : ℝ) ≤ (1 / 2 ^ 256 : ℝ) ^ (511 / 512 : ℝ) := by
      have := Real.rpow_le_rpow_of_exponent_ge x0 x1 (by norm_num : (511 / 512 : ℝ) ≤ 1)
      rwa [Real.rpow_one] at this
    calc (1 : ℝ) < (2 : ℝ) ^ 257 * (1 / 2 ^ 256) := by
          rw [show (257 : ℕ) = 256 + 1 from rfl, pow_succ, mul_comm, ← mul_assoc, one_div_mul_cancel (by positivity), one_mul]
          norm_num
      _ ≤ (2 : ℝ) ^ (2 ^ 14 : ℕ) * (1 / 2 ^ 256) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by norm_num)) (by positivity)
      _ ≤ _ := mul_le_mul hA hx (by positivity) (by positivity)
      _ ≤ _ := le_add_of_nonneg_right (by positivity)

theorem figure_le (q d h : ℝ) : concrete q d h 0 0 0 ≤
    (2.001 * √(d * q / 2 ^ 254) + 1 / 2 ^ 160 + √(h / 2 ^ 254 + 1 / 2 ^ 82 + 1 / 2 ^ 87 + 1 / 2 ^ 100)) ^ 2 := by
  have a0 := theta_le 50 (x := 0 + 1 / 2 ^ 4900) (by positivity)
    (by rw [zero_add]; exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have b0 : (0 : ℝ) ≤ 1.003 * (0 + 1 / 2 ^ 4900 : ℝ) ^ (511 / 512 : ℝ) + 1 / 2 ^ 139 := by positivity
  have b1 : 1.003 * (0 + 1 / 2 ^ 4900 : ℝ) ^ (511 / 512 : ℝ) + 1 / 2 ^ 139 ≤ 1 / 2 ^ (4 * 34) := by
    calc _ ≤ 1.003 * (1 / 2 ^ (3 * 50) : ℝ) + 1 / 2 ^ 139 := by gcongr
      _ ≤ _ := by norm_num
  have c1 := theta_le 34 b0 b1
  have hS : 0 + h / 2 ^ 254 + 1 / 2 ^ 82 + 1 / 2 ^ 87 + 0 + 1.001 * (1.003 * (1.003 * (0 + 1 / 2 ^ 4900 : ℝ) ^ (511 / 512 : ℝ) +
      1 / 2 ^ 139) ^ (511 / 512 : ℝ) + 1 / 2 ^ 139) ≤ h / 2 ^ 254 + 1 / 2 ^ 82 + 1 / 2 ^ 87 + 1 / 2 ^ 100 := by
    have : 1.001 * (1.003 * (1 / 2 ^ (3 * 34) : ℝ) + 1 / 2 ^ 139) ≤ 1 / 2 ^ 100 := by norm_num
    linarith
  unfold concrete
  exact pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (Real.sqrt_le_sqrt hS)) 2
theorem values : Values := by
  constructor
  · refine (figure_le _ _ _).trans ?_
    have e1 : √((2 : ℝ) ^ 32 * 2 ^ 180 / 2 ^ 254) = 1 / 2 ^ 21 := by
      rw [show (2 : ℝ) ^ 32 * 2 ^ 180 / 2 ^ 254 = (1 / 2 ^ 21) ^ 2 by norm_num]; exact Real.sqrt_sq (by positivity)
    have e2 : √((2 : ℝ) ^ 180 / 2 ^ 254 + 1 / 2 ^ 82 + 1 / 2 ^ 87 + 1 / 2 ^ 100) ≤ 1.003 / 2 ^ 37 :=
      (Real.sqrt_le_sqrt (by norm_num : _ ≤ (1.003 / 2 ^ 37 : ℝ) ^ 2)).trans_eq (Real.sqrt_sq (by positivity))
    rw [e1]
    calc _ ≤ (2.001 * (1 / 2 ^ 21) + 1 / 2 ^ 160 + 1.003 / 2 ^ 37 : ℝ) ^ 2 := by gcongr
      _ ≤ 1 / 2 ^ 39 := by norm_num
  · refine (figure_le _ _ _).trans ?_
    have e1 : √((2 : ℝ) ^ 32 * 2 ^ 128 / 2 ^ 254) = 1 / 2 ^ 47 := by
      rw [show (2 : ℝ) ^ 32 * 2 ^ 128 / 2 ^ 254 = (1 / 2 ^ 47) ^ 2 by norm_num]; exact Real.sqrt_sq (by positivity)
    have e2 : √((2 : ℝ) ^ 128 / 2 ^ 254 + 1 / 2 ^ 82 + 1 / 2 ^ 87 + 1 / 2 ^ 100) ≤ 1.016 / 2 ^ 41 :=
      (Real.sqrt_le_sqrt (by norm_num : _ ≤ (1.016 / 2 ^ 41 : ℝ) ^ 2)).trans_eq (Real.sqrt_sq (by positivity))
    rw [e1]
    calc _ ≤ (2.001 * (1 / 2 ^ 47) + 1 / 2 ^ 160 + 1.016 / 2 ^ 41 : ℝ) ^ 2 := by gcongr
      _ ≤ 1 / 2 ^ 81 := by norm_num
end MoulinMajority.AllKeys.Witness
