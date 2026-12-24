import MoulinCores.Proof.Coin.Digits
import MoulinCores.Proof.Table.Magnitudes
import Common.Laws

/-! # The tail of the coin -/
noncomputable section
namespace MoulinCores
open Common Finset Classical
open scoped ENNReal
namespace CoinCheck

/-- The number with the digits `d`. -/
def digitsValue (d : Fin 10 → Fin 16) : ℕ := ∑ i, 16 ^ i.val * (d i).val

theorem digitsValue_eq (d : Fin 10 → Fin 16) : digitsValue d = (finFunctionFinEquiv d).val := by
  rw [finFunctionFinEquiv_apply]; exact sum_congr rfl fun i _ => mul_comm _ _
theorem digitsValue_lt (d : Fin 10 → Fin 16) : digitsValue d < 2 ^ 40 := by
  rw [digitsValue_eq]; exact (finFunctionFinEquiv d).2.trans_le (by norm_num)
theorem sum_digits (f : ℕ → ℝ) : ∑ d, f (digitsValue d) = ∑ g ∈ range (2 ^ 40), f g := by
  simp only [digitsValue_eq]
  rw [finFunctionFinEquiv.sum_comp fun g : Fin (16 ^ 10) => f g.val, Fin.sum_univ_eq_sum_range, show 16 ^ 10 = 2 ^ 40 by norm_num]

/-- With exact masses the tail is geometric. -/
theorem exact_tail {r : ℝ} (r0 : 0 < r) (r1 : r < 1) {y : ℕ} (hy : y ≤ 2 ^ 40) :
    ∑ d : Fin 10 → Fin 16, (∏ i : Fin 10, (r ^ 16 ^ i.val) ^ (d i).val / ∑ j : Fin 16, (r ^ 16 ^ i.val) ^ j.val) *
      (r ^ 2 ^ 40 + (1 - r ^ 2 ^ 40) * if y ≤ digitsValue d then 1 else 0) = r ^ y := by
  have hp (d : Fin 10 → Fin 16) : ∏ i : Fin 10, (r ^ 16 ^ i.val) ^ (d i).val = r ^ digitsValue d := by
    rw [digitsValue, ← prod_pow_eq_pow_sum]; exact prod_congr rfl fun i _ => by rw [← pow_mul]
  generalize hM : 2 ^ 40 = M at *
  have hW : ∏ i : Fin 10, ∑ j : Fin 16, (r ^ 16 ^ i.val) ^ j.val = ∑ g ∈ range M, r ^ g := by
    rw [prod_univ_sum, Fintype.piFinset_univ, ← hM, ← sum_digits]; exact sum_congr rfl fun d _ => hp d
  have hG : (∑ g ∈ range M, r ^ g) * (1 - r) = 1 - r ^ M := by rw [mul_comm, mul_neg_geom_sum]
  have hY : (∑ g ∈ range y, r ^ g) * (1 - r) = 1 - r ^ y := by rw [mul_comm, mul_neg_geom_sum]
  have hS : ∑ g ∈ range M, (if y ≤ g then r ^ g else 0) = ∑ g ∈ range M, r ^ g - ∑ g ∈ range y, r ^ g := by
    rw [← sum_filter, ← sum_Ico_eq_sub _ hy]; congr 1; ext g; simp [and_comm]
  have hM0 : 0 < M := by rw [← hM]; positivity
  have pos : 0 < ∑ g ∈ range M, r ^ g := sum_pos (fun _ _ => pow_pos r0 _) ⟨0, mem_range.2 hM0⟩
  simp only [prod_div_distrib, hp, hW]
  have := sum_digits fun g => r ^ g / (∑ g ∈ range M, r ^ g) * (r ^ M + (1 - r ^ M) * if y ≤ g then 1 else 0)
  rw [this, hM]
  have e (g : ℕ) : r ^ g / (∑ g ∈ range M, r ^ g) * (r ^ M + (1 - r ^ M) * if y ≤ g then 1 else 0) =
      (r ^ M * r ^ g + (1 - r ^ M) * if y ≤ g then r ^ g else 0) / ∑ g ∈ range M, r ^ g := by
    split_ifs <;> ring
  simp only [e]
  rw [← sum_div, sum_add_distrib, ← mul_sum, ← mul_sum, hS, div_eq_iff pos.ne']
  generalize ∑ g ∈ range M, r ^ g = W at *
  generalize ∑ g ∈ range y, r ^ g = V at *
  have h1 : 1 - r ≠ 0 := by linarith
  apply mul_right_cancel₀ h1
  linear_combination (1 - r ^ y) * hG - (1 - r ^ M) * hY

/-- The tail as a finite sum of masses. -/
theorem coin_tail (k : ℕ) {y : ℕ} (hy : y ≤ 2 ^ 40) : ((coin k).toOuterMeasure {E | y ≤ E}).toReal =
    ∑ d : Fin 10 → Fin 16, (∏ i, (byMass (digitMasses k i) (d i)).toReal) *
      ((byMass (topMasses k) 1).toReal + (byMass (topMasses k) 0).toReal * if y ≤ digitsValue d then 1 else 0) := by
  change (PMF.toOuterMeasure ((each 10 fun i => byMass (digitMasses k i)).bind fun d => (byMass (topMasses k)).bind fun top =>
    PMF.pure (if top = 1 then 2 ^ 40 + digitsValue d % 2 ^ 29 else digitsValue d)) _).toReal = _
  simp only [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_pure_apply, tsum_fintype, Fin.sum_univ_succ (n := 1), Fin.sum_univ_succ (n := 0), Fin.sum_univ_zero, add_zero, Fin.succ_zero_eq_one, each_apply, Set.mem_ofPred_eq]
  rw [ENNReal.toReal_sum]
  · refine sum_congr rfl fun d _ => ?_
    have : y ≤ 2 ^ 40 + digitsValue d % 2 ^ 29 := hy.trans (Nat.le_add_right _ _)
    rw [ENNReal.toReal_mul, ENNReal.toReal_prod, if_neg (show (0 : Fin 2) ≠ 1 by decide), if_pos trivial, if_pos this, mul_one]
    congr 1
    split_ifs
    · rw [mul_one, mul_one, add_comm, ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    · simp
  · intro d _
    refine ENNReal.mul_ne_top (ENNReal.prod_ne_top fun i _ => PMF.apply_ne_top _ _) (ENNReal.add_ne_top.2 ⟨?_, ?_⟩) <;>
      exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (by split_ifs <;> simp)

theorem coin_lt (k : ℕ) {E : ℕ} (h : E ∈ (coin k).support) : E < 2 ^ 40 + 2 ^ 29 := by
  change E ∈ PMF.support ((each 10 fun i => byMass (digitMasses k i)).bind fun d => (byMass (topMasses k)).bind fun top =>
    PMF.pure (if top = 1 then 2 ^ 40 + digitsValue d % 2 ^ 29 else digitsValue d)) at h
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at h
  obtain ⟨d, -, t, -, rfl⟩ := h
  have := digitsValue_lt d
  have := Nat.mod_lt (digitsValue d) (show 0 < 2 ^ 29 by positivity)
  split_ifs <;> omega

theorem rate_cast {k : ℕ} (hk : Scale k) (i : ℕ) : (rate k i : ℝ) = 16 ^ i * (circle k / 2 ^ 41) := by
  have : (k : ℝ) ≠ 0 := by rcases hk with rfl | rfl | rfl <;> norm_num
  simp only [rate, circle, stepSize]; push_cast; field_simp
theorem circle_pos {k : ℕ} (hk : Scale k) : 0 < circle k := by
  have : (0 : ℝ) < k := by rcases hk with rfl | rfl | rfl <;> norm_num
  simp only [circle, stepSize]; positivity

/-- The ratio `exp (-L/2^41)` of the tail. -/
def ratio (k : ℕ) : ℝ := Real.exp (-(circle k / 2 ^ 41))
theorem ratio_pow (k n : ℕ) : ratio k ^ n = Real.exp (-(n * circle k / 2 ^ 41)) := by
  rw [ratio, ← Real.exp_nat_mul]; congr 1; ring
theorem digitMasses_eq (k : ℕ) (i : Fin 10) : digitMasses k i = restAtZero 51 fun j : Fin 16 =>
    nearest (2 ^ 51 * (ratio k ^ 16 ^ i.val) ^ j.val / ∑ l : Fin 16, (ratio k ^ 16 ^ i.val) ^ l.val) := by
  have e (j : Fin 16) : (ratio k ^ 16 ^ i.val) ^ j.val = Real.exp (-(16 ^ i.val * j.val * circle k / 2 ^ 41)) := by
    rw [← pow_mul, ratio_pow]; push_cast; rfl
  simp only [e]; rfl
theorem topMasses_eq (k : ℕ) : topMasses k = restAtZero 47 fun _ => nearest (2 ^ 47 * (ratio k ^ 16 ^ 9) ^ 16) := by
  rw [← pow_mul, ratio_pow, topMasses]
  congr 5; push_cast; ring_nf
theorem ratio_mem {k : ℕ} (hk : Scale k) (i : ℕ) (h0 : 0 ≤ rate k i) (h1 : rate k i ≤ 1 / 40) :
    (lo (rate k i) : ℝ) ≤ ratio k ^ 16 ^ i ∧ ratio k ^ 16 ^ i ≤ hi (rate k i) := by
  have := encl h0 h1
  rwa [rate_cast hk, ← mul_div_assoc, show (16 : ℝ) ^ i = (16 ^ i : ℕ) by push_cast; rfl, ← ratio_pow] at this

theorem digit_sum {k : ℕ} (hk : Scale k) (i : Fin 10) : ∑ j, digitMasses k i j = 2 ^ 51 := by
  obtain ⟨h0, h1, ok⟩ := (scaleOk hk).1 i
  rw [digitMasses_eq]; exact (digit (ratio_mem hk i h0 h1).1 (ratio_mem hk i h0 h1).2 ok).1
theorem top_sum {k : ℕ} (hk : Scale k) : ∑ j, topMasses k j = 2 ^ 47 := by
  obtain ⟨h0, h1, -⟩ := (scaleOk hk).1 9
  rw [topMasses_eq]; exact (top (ratio_mem hk 9 h0 h1).1 (ratio_mem hk 9 h0 h1).2 (scaleOk hk).2.1).1

theorem le_coinError : (174 / 100 / 2 ^ 44 : ℝ) ≤ bits 43.2 := by
  have h : (174 / 100 : ℝ) ≤ 2 ^ (4 / 5 : ℝ) := by
    rw [← pow_le_pow_iff_left₀ (by norm_num) (by positivity) (show 5 ≠ 0 by norm_num), ← Real.rpow_natCast (2 ^ (4 / 5 : ℝ)),
      ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [bits, show -(43.2 : ℝ) = 4 / 5 - (44 : ℕ) by norm_num, Real.rpow_sub (by norm_num), Real.rpow_natCast]
  gcongr

end CoinCheck
open CoinCheck

theorem coinTail : CoinTail := by
  intro k hk
  refine ⟨fun E => coin_lt k, fun y hy => ?_⟩
  obtain ⟨dig, tp, most, least⟩ := scaleOk hk
  have r0 : 0 < ratio k := Real.exp_pos _
  have r1 : ratio k < 1 := Real.exp_lt_one_iff.2 (by have := circle_pos hk; simp only [Left.neg_neg_iff]; positivity)
  have hd (i : Fin 10) (j : Fin 16) := (digit (ratio_mem hk i (dig i).1 (dig i).2.1).1 (ratio_mem hk i (dig i).1 (dig i).2.1).2
    (dig i).2.2).2 j
  have ht := (top (ratio_mem hk 9 (dig 9).1 (dig 9).2.1).1 (ratio_mem hk 9 (dig 9).1 (dig 9).2.1).2 tp).2
  simp only [← digitMasses_eq] at hd
  simp only [← topMasses_eq] at ht
  rw [← pow_mul, show 16 ^ 9 * 16 = 2 ^ 40 by norm_num] at ht
  have e0 (i : Fin 10) : (0 : ℝ) ≤ err k i.castSucc ∧ (err k i.castSucc : ℝ) ≤ 1 :=
    ⟨by exact_mod_cast (dig i).2.2.2.1, by exact_mod_cast (dig i).2.2.2.2.1⟩
  have e1 : (0 : ℝ) ≤ err k 10 ∧ (err k 10 : ℝ) ≤ 1 := ⟨by exact_mod_cast tp.2.1, by exact_mod_cast tp.2.2.1⟩
  have most' := (Rat.cast_le (K := ℝ)).2 most
  have least' := (Rat.cast_le (K := ℝ)).2 least
  push_cast at most' least'
  have exact := exact_tail r0 r1 hy
  rw [coin_tail k hy, ← ratio_pow]
  simp only [byMass_toReal _ (digit_sum hk _) (by positivity), byMass_toReal _ (top_sum hk) (by positivity)]
  push_cast
  have τ0 : 0 < ratio k ^ 2 ^ 40 := pow_pos r0 _
  have τ1 : ratio k ^ 2 ^ 40 ≤ 1 := pow_le_one₀ r0.le r1.le
  generalize ratio k ^ 2 ^ 40 = τ at *
  have w0 (i : Fin 10) (j : Fin 16) : 0 ≤ (ratio k ^ 16 ^ i.val) ^ j.val / ∑ l : Fin 16, (ratio k ^ 16 ^ i.val) ^ l.val := by positivity
  generalize hT : (∑ d : Fin 10 → Fin 16, (∏ i, (digitMasses k i (d i) : ℝ) / 2 ^ 51) *
    ((topMasses k 1 : ℝ) / 2 ^ 47 + (topMasses k 0 : ℝ) / 2 ^ 47 * if y ≤ digitsValue d then 1 else 0)) = T
  have up : T ≤ (∏ i : Fin 10, (1 + (err k i.castSucc : ℝ))) * (1 + err k 10) * ratio k ^ y := by
    rw [← hT, ← exact, mul_sum]
    refine sum_le_sum fun d _ => ?_
    rw [mul_mul_mul_comm, ← prod_mul_distrib]
    refine mul_le_mul (prod_le_prod₀ (fun i _ => by positivity) fun i _ => (hd i (d i)).2) ?_ (by positivity)
      (prod_nonneg fun i _ => mul_nonneg (by linarith [(e0 i).1]) (w0 i _))
    split_ifs <;> nlinarith [ht.2.1, ht.2.2.2]
  have down : (∏ i : Fin 10, (1 - (err k i.castSucc : ℝ))) * (1 - err k 10) * ratio k ^ y ≤ T := by
    rw [← hT, ← exact, mul_sum]
    refine sum_le_sum fun d _ => ?_
    rw [mul_mul_mul_comm, ← prod_mul_distrib]
    refine mul_le_mul (prod_le_prod₀ (fun i _ => mul_nonneg (by linarith [(e0 i).2]) (w0 i _)) fun i _ => (hd i (d i)).1) ?_
      (mul_nonneg (by linarith [e1.2]) (by split_ifs <;> linarith)) (prod_nonneg fun i _ => by positivity)
    split_ifs <;> nlinarith [ht.1, ht.2.2.1]
  have ry : 0 < ratio k ^ y := pow_pos r0 _
  refine le_trans (abs_le.2 ⟨?_, ?_⟩) le_coinError
  · rw [le_sub_iff_add_le, le_div_iff₀ ry]; nlinarith
  · rw [sub_le_iff_le_add, div_le_iff₀ ry]; nlinarith

theorem aliasTables : Alias := ⟨alias_exists, sum_magnitudes, magnitudes_eq_zero,
  fun _ hk => ⟨fun i => (digit_sum hk i).trans (by norm_num), top_sum hk⟩⟩

end MoulinCores
