import AllLive.Witness.SharpLoop
/-! # The Hermite coefficients of the stock row for 3 of 5 -/
namespace AllLive.Witness
open Finset MomentMatching
open scoped Nat
set_option exponentiation.threshold 500

def weights : List (ℕ × ℕ) := gaussTab unit (1 / 800) 60 201
def place (j : ℕ) : ℤ := 100 * j - 19857
def jumpZ (j : ℕ) : ℤ := (stock3of5Table.getD (j + 1) 0 : ℕ) - (stock3of5Table.getD j 0 : ℕ)
def weightZ (j : ℕ) : ℤ := jumpZ j * (weights.getD (j - 200 : ℤ).natAbs 0).1
def slack : ℕ := 401 * 2 ^ 63 * 10 ^ 5
def modulus : ℕ := 2 ^ 4600
def start (M : ℕ) : List Lane := (List.range 401).map fun j => forceInt (weightZ j) fun w => forceInt (place j) fun a =>
  (decide (a < 0), a.natAbs, residue M w, residue M (w * a))
def sizes : List ℕ := force modulus fun M => force slack fun w => runL M w 269 0 (start M) rateA rateR 1 20143
theorem modulus_large : 2 * (401 * (2 ^ 63 * unit * heV 270)) < modulus := by decide +kernel
theorem weights_narrow : ∀ e ∈ weights, e.2 ≤ e.1 + 10 ^ 5 := by decide +kernel
attribute [local irreducible] unit weights rateA rateR scale0 stock3of5Table slack modulus
theorem start_eq (M : ℕ) : start M = lanes M place weightZ 0 := by simp [start, lanes, forceInt_eq, heZ]
/-- The moment of order `k`, scaled. -/
noncomputable def scaled (k : ℕ) : ℝ := √(2 * Real.pi) * moment stock3of5 k * scale0 * 2000 ^ k
theorem jump_eq (j : ℕ) : jump stock3of5 j = jumpZ j / 2 ^ 63 := by
  rw [jump, entry_eq, entry_eq, jumpZ]; push_cast; ring
theorem weights_encl {j : ℕ} (hj : j < 401) : Encl unit (weights.getD (j - 200 : ℤ).natAbs 0) (Real.exp (-edge stock3of5 j ^ 2 / 2)) := by
  have := gaussTab_encl unit_pos (lam := 1 / 800) (by norm_num [abs_of_pos]) (t := 60) (n := 201) (k := (j - 200 : ℤ).natAbs)
    (by norm_num) (by omega)
  unfold weights
  convert this using 2
  rw [Nat.cast_natAbs, Int.cast_abs, sq_abs]; simp only [edge, stock3of5]; push_cast; ring
theorem weight_near {j : ℕ} (hj : j < 401) :
    |unit * Real.exp (-edge stock3of5 j ^ 2 / 2) - (weights.getD (j - 200 : ℤ).natAbs 0).1| ≤ 10 ^ 5 := by
  obtain ⟨a, b⟩ := weights_encl hj
  have l : weights.length = 201 := by unfold weights; exact chain_length ..
  have := weights_narrow (weights.getD (j - 200 : ℤ).natAbs 0) (by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
  have := (Nat.cast_le (α := ℝ)).2 this
  push_cast at this; rw [abs_le]; constructor <;> linarith
theorem jumpZ_le (j : ℕ) : |(jumpZ j : ℝ)| ≤ 2 ^ 63 := by
  have := abs_jump_le (r := stock3of5) j
  rwa [jump_eq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 63), div_le_one (by positivity)] at this
theorem place_le {j : ℕ} (hj : j < 401) : |place j| ≤ 20143 := by unfold place; rw [abs_le]; constructor <;> omega
theorem sums_small (k : ℕ) (hk : k < 270) : 2 * |∑ j ∈ range 401, weightZ j * heZ (place j) k| < modulus := by
  have := Int.ofNat_lt.2 modulus_large
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ ((2 ^ 63 * unit * heV 270 : ℕ) : ℤ)
    fun j hj => ?_).trans_eq (by rw [card_range, nsmul_eq_mul]))) (by norm_num)) (by rw [Nat.cast_mul, Nat.cast_mul] at this; exact this)
  have hj := mem_range.1 hj
  have a : |jumpZ j| ≤ 2 ^ 63 := by exact_mod_cast jumpZ_le j
  have b : ((weights.getD (j - 200 : ℤ).natAbs 0).1 : ℤ) ≤ unit := by
    have := (weights_encl hj).1.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) (Real.exp_le_one_iff.2
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) zero_le_two)))
    exact_mod_cast this
  have c : |heZ (place j) k| ≤ heV 270 := (heZ_le (place_le hj) k).trans (Int.ofNat_le.2 (heV_mono hk.le))
  rw [weightZ, abs_mul, abs_mul, Nat.abs_cast, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_le_mul (mul_le_mul a b (Nat.cast_nonneg _) (by norm_num)) c (abs_nonneg _) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
theorem scaled_step (k : ℕ) : |scaled (k + 1) - (143 * scaled k + 40000 * (∑ j ∈ range 401, weightZ j * heZ (place j) k : ℤ))| ≤
    40000 * (slack * heV k) := by
  have q0 : √(2 * Real.pi) ≠ 0 := by positivity
  have B : stock3of5.B = 143 / 2000 := by norm_num [Row.B, stock3of5]
  have e : scaled (k + 1) - (143 * scaled k + 40000 * (∑ j ∈ range 401, weightZ j * heZ (place j) k : ℤ)) = 40000 * ∑ j ∈ range 401,
      jumpZ j * (unit * Real.exp (-edge stock3of5 j ^ 2 / 2) - (weights.getD (j - 200 : ℤ).natAbs 0).1) * heZ (place j) k := by
    have x (j : ℕ) : edge stock3of5 j + 143 / 2000 = (place j : ℝ) / 2000 := by simp only [edge, place, stock3of5]; push_cast; ring
    have m : 20 * stock3of5.m + 1 = 401 := rfl
    simp only [scaled, moment_succ', B, m, x, jump_eq, scale0_cast, pdf0, ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one,
      sub_zero, weightZ]
    push_cast
    simp only [heZ_cast, mul_add, add_mul, mul_sum, sum_mul, mul_sub, sub_mul, sum_sub_distrib]
    rw [← sub_sub]; congr 1
    rw [sub_eq_iff_eq_add, add_comm]; congr 1
    · exact sum_congr rfl fun j _ => by field_simp; ring
    · ring
  rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 40000)]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ (2 ^ 63 * 10 ^ 5 * (heV k : ℝ)) fun j hj => ?_).trans
    (by rw [card_range, slack]; push_cast; simp; linarith))) (by norm_num)
  have hj := mem_range.1 hj
  have a := jumpZ_le j
  have b : |(heZ (place j) k : ℝ)| ≤ heV k := by
    exact_mod_cast heZ_le (place_le hj) k
  rw [abs_mul, abs_mul]; gcongr; exact weight_near hj
theorem scaled_le {i : ℕ} (hi : i < 269) : |scaled (i + 1)| ≤ (sizes.getD i 0 : ℕ) := by
  have h0 : |scaled 0 - (rateA : ℤ)| ≤ rateR := by
    obtain ⟨a, b⟩ := rate_encl
    rw [scaled, moment_zero, scale0_cast, abs_le]; push_cast; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) rateR]
  have := runL_bound (lt_of_le_of_lt (Nat.zero_le _) modulus_large) sums_small scaled_step 269 0 rateA rateR (by norm_num) h0 i hi
  rw [← start_eq, zero_add, add_comm] at this
  rw [sizes, force_eq, force_eq]; exact this
/-- Bounds on `2^200 R̂_k²` for `k = 1, 2, ⋯`, where `den` holds `A² 4000000^k k!`. -/
def squares : ℕ → ℕ → List ℕ → List ℕ
  | _, _, [] => []
  | k, den, b :: l => force (den * (4000000 * (k + 1))) fun den' => force (b * b * 2 ^ 200 / den' + 1) fun u => u :: squares (k + 1) den' l
theorem squares_getD (A : ℕ) : ∀ (l : List ℕ) (k i : ℕ), i < l.length → (squares k (A * (4000000 ^ k * k !)) l).getD i 0 =
    l.getD i 0 * l.getD i 0 * 2 ^ 200 / (A * (4000000 ^ (k + 1 + i) * (k + 1 + i)!)) + 1
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | b :: l, k, i, h => by
    have e : A * (4000000 ^ k * k !) * (4000000 * (k + 1)) = A * (4000000 ^ (k + 1) * (k + 1)!) := by rw [Nat.factorial_succ]; ring
    simp only [squares, force_eq, e]
    cases i with
    | zero => rfl
    | succ i => rw [List.getD_cons_succ, List.getD_cons_succ, squares_getD A l (k + 1) i (by simpa using h), show k + 1 + 1 + i = k + 1 + (i + 1) by omega]
def squares0 : List ℕ := squares 0 (rateA * rateA * (4000000 ^ 0 * 0 !)) sizes
theorem coef_sq_le {i : ℕ} (hi : i < 269) : coefH (δf stock3of5.B rule0) (i + 1) ^ 2 ≤ (squares0.getD i 0 : ℕ) / 2 ^ 200 := by
  have A0 : 0 < rateA := by
    have := rate_lo; by_contra n
    rw [Nat.eq_zero_of_not_pos n, zero_mul, Nat.le_zero, mul_eq_zero] at this
    have s := scale0_cast; have : (0 : ℝ) < unit := by exact_mod_cast unit_pos
    rcases ‹_ ∨ _› with c | c
    · norm_num at c
    · rw [c] at s; push_cast at s; linarith
  have A0' : (0 : ℝ) < rateA := by exact_mod_cast A0
  have l : i < sizes.length := by rwa [sizes, force_eq, force_eq, runL_length]
  rw [squares0, squares_getD _ _ 0 i l, coefH_δf plain0, if_neg (Nat.succ_ne_zero i), zero_add, add_comm 1 i]
  set b := sizes.getD i 0
  set den := rateA * rateA * (4000000 ^ (i + 1) * (i + 1)!)
  have d0 : 0 < den := by positivity
  have up := (Nat.cast_lt (α := ℝ)).2 (Nat.lt_div_mul_add (a := b * b * 2 ^ 200) d0)
  have s := scaled_le hi
  have lo := rate_encl.1
  rw [← scale0_cast] at lo
  have p0 : 0 < stock3of5.p := by linarith [plain0.half]
  have f0 : (0 : ℝ) < ((i + 1)! : ℕ) := by positivity
  have key : moment stock3of5 (i + 1) ^ 2 * den ≤ b * b * (stock3of5.p ^ 2 * (i + 1)!) := by
    have s2 : scaled (i + 1) ^ 2 ≤ b * b := by rw [← sq_abs, ← sq]; exact pow_le_pow_left₀ (abs_nonneg _) s 2
    have a2 : (rateA : ℝ) * rateA ≤ (√(2 * Real.pi) * stock3of5.p * scale0) ^ 2 := by rw [← sq]; exact pow_le_pow_left₀ A0'.le lo 2
    calc _ = moment stock3of5 (i + 1) ^ 2 * (2000 ^ (i + 1)) ^ 2 * (i + 1)! * (rateA * rateA) := by
          simp only [den]; push_cast; rw [← pow_mul, mul_comm (i + 1), pow_mul]; norm_num; ring
      _ ≤ moment stock3of5 (i + 1) ^ 2 * (2000 ^ (i + 1)) ^ 2 * (i + 1)! * (√(2 * Real.pi) * stock3of5.p * scale0) ^ 2 := by gcongr
      _ = scaled (i + 1) ^ 2 * (stock3of5.p ^ 2 * (i + 1)!) := by unfold scaled; ring
      _ ≤ _ := by gcongr
  have d0' : (0 : ℝ) < den := by exact_mod_cast d0
  rw [div_pow, mul_pow, Real.sq_sqrt f0.le, div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast at up ⊢
  have := mul_le_mul_of_nonneg_right up.le (show 0 ≤ stock3of5.p ^ 2 * ((i + 1)! : ℕ) by positivity)
  refine le_of_mul_le_mul_right ?_ d0'
  nlinarith
end AllLive.Witness
