import Graupel.Statement.Plain
/-! # Graupel: the cosines of the challenge filter as a list of numbers

The filter on challenges reads `round (2 ^ 24 cos (π k / 256))`. The list `COSN` holds these 512 values, each raised by
`2 ^ 24`, and `cosine_eq` shows that they are right. The kernel checks Taylor polynomials of the cosine and the sine at
rational points for `k ≤ 64`, and the symmetries of the cosine give the rest. -/
namespace Graupel.Literals.Cosine

/-- The value at k plus 2 ^ 24, for k from 0 to 511. -/
def COSN : List ℕ := [
  33554432, 33553169, 33549379, 33543063, 33534223, 33522859, 33508973, 33492568, 33473645, 33452208, 33428260,
  33401804, 33372844, 33341385, 33307432, 33270989, 33232062, 33190658, 33146781, 33100440, 33051640, 33000389,
  32946695, 32890566, 32832011, 32771037, 32707655, 32641874, 32573704, 32503155, 32430238, 32354963, 32277342,
  32197388, 32115111, 32030524, 31943640, 31854472, 31763033, 31669338, 31573400, 31475233, 31374853, 31272275,
  31167514, 31060586, 30951507, 30840293, 30726961, 30611529, 30494013, 30374431, 30252802, 30129144, 30003474,
  29875813, 29746179, 29614592, 29481072, 29345639, 29208313, 29069115, 28928066, 28785187, 28640499, 28494025,
  28345787, 28195806, 28044106, 27890709, 27735638, 27578917, 27420569, 27260619, 27099089, 26936006, 26771392,
  26605273, 26437674, 26268621, 26098138, 25926251, 25752987, 25578370, 25402429, 25225188, 25046675, 24866917,
  24685941, 24503773, 24320442, 24135975, 23950400, 23763745, 23576037, 23387306, 23197579, 23006885, 22815253,
  22622711, 22429290, 22235017, 22039922, 21844035, 21647385, 21450001, 21251914, 21053152, 20853747, 20653728,
  20453125, 20251968, 20050288, 19848116, 19645481, 19442413, 19238945, 19035106, 18830926, 18626438, 18421671,
  18216656, 18011425, 17806007, 17600435, 17394739, 17188949, 16983098, 16777216, 16571334, 16365483, 16159693,
  15953997, 15748425, 15543007, 15337776, 15132761, 14927994, 14723506, 14519326, 14315487, 14112019, 13908951,
  13706316, 13504144, 13302464, 13101307, 12900704, 12700685, 12501280, 12302518, 12104431, 11907047, 11710397,
  11514510, 11319415, 11125142, 10931721, 10739179, 10547547, 10356853, 10167126, 9978395, 9790687, 9604032,
  9418457, 9233990, 9050659, 8868491, 8687515, 8507757, 8329244, 8152003, 7976062, 7801445, 7628181, 7456294,
  7285811, 7116758, 6949159, 6783040, 6618426, 6455343, 6293813, 6133863, 5975515, 5818794, 5663723, 5510326,
  5358626, 5208645, 5060407, 4913933, 4769245, 4626366, 4485317, 4346119, 4208793, 4073360, 3939840, 3808253,
  3678619, 3550958, 3425288, 3301630, 3180001, 3060419, 2942903, 2827471, 2714139, 2602925, 2493846, 2386918,
  2282157, 2179579, 2079199, 1981032, 1885094, 1791399, 1699960, 1610792, 1523908, 1439321, 1357044, 1277090,
  1199469, 1124194, 1051277, 980728, 912558, 846777, 783395, 722421, 663866, 607737, 554043, 502792, 453992,
  407651, 363774, 322370, 283443, 247000, 213047, 181588, 152628, 126172, 102224, 80787, 61864, 45459, 31573,
  20209, 11369, 5053, 1263, 0, 1263, 5053, 11369, 20209, 31573, 45459, 61864, 80787, 102224, 126172, 152628,
  181588, 213047, 247000, 283443, 322370, 363774, 407651, 453992, 502792, 554043, 607737, 663866, 722421, 783395,
  846777, 912558, 980728, 1051277, 1124194, 1199469, 1277090, 1357044, 1439321, 1523908, 1610792, 1699960, 1791399,
  1885094, 1981032, 2079199, 2179579, 2282157, 2386918, 2493846, 2602925, 2714139, 2827471, 2942903, 3060419,
  3180001, 3301630, 3425288, 3550958, 3678619, 3808253, 3939840, 4073360, 4208793, 4346119, 4485317, 4626366,
  4769245, 4913933, 5060407, 5208645, 5358626, 5510326, 5663723, 5818794, 5975515, 6133863, 6293813, 6455343,
  6618426, 6783040, 6949159, 7116758, 7285811, 7456294, 7628181, 7801445, 7976062, 8152003, 8329244, 8507757,
  8687515, 8868491, 9050659, 9233990, 9418457, 9604032, 9790687, 9978395, 10167126, 10356853, 10547547, 10739179,
  10931721, 11125142, 11319415, 11514510, 11710397, 11907047, 12104431, 12302518, 12501280, 12700685, 12900704,
  13101307, 13302464, 13504144, 13706316, 13908951, 14112019, 14315487, 14519326, 14723506, 14927994, 15132761,
  15337776, 15543007, 15748425, 15953997, 16159693, 16365483, 16571334, 16777216, 16983098, 17188949, 17394739,
  17600435, 17806007, 18011425, 18216656, 18421671, 18626438, 18830926, 19035106, 19238945, 19442413, 19645481,
  19848116, 20050288, 20251968, 20453125, 20653728, 20853747, 21053152, 21251914, 21450001, 21647385, 21844035,
  22039922, 22235017, 22429290, 22622711, 22815253, 23006885, 23197579, 23387306, 23576037, 23763745, 23950400,
  24135975, 24320442, 24503773, 24685941, 24866917, 25046675, 25225188, 25402429, 25578370, 25752987, 25926251,
  26098138, 26268621, 26437674, 26605273, 26771392, 26936006, 27099089, 27260619, 27420569, 27578917, 27735638,
  27890709, 28044106, 28195806, 28345787, 28494025, 28640499, 28785187, 28928066, 29069115, 29208313, 29345639,
  29481072, 29614592, 29746179, 29875813, 30003474, 30129144, 30252802, 30374431, 30494013, 30611529, 30726961,
  30840293, 30951507, 31060586, 31167514, 31272275, 31374853, 31475233, 31573400, 31669338, 31763033, 31854472,
  31943640, 32030524, 32115111, 32197388, 32277342, 32354963, 32430238, 32503155, 32573704, 32641874, 32707655,
  32771037, 32832011, 32890566, 32946695, 33000389, 33051640, 33100440, 33146781, 33190658, 33232062, 33270989,
  33307432, 33341385, 33372844, 33401804, 33428260, 33452208, 33473645, 33492568, 33508973, 33522859, 33534223,
  33543063, 33549379, 33553169]
/-- The value at k, for k below 512. -/
def COS (k : ℕ) : ℤ := (COSN.getD k (2 ^ 24) : ℤ) - 2 ^ 24

/-- The Taylor polynomials of the cosine and the sine, of degree 14 and 15. -/
noncomputable def Pc (θ : ℝ) : ℝ := ∑ i ∈ Finset.range 8, (-1 : ℝ) ^ i * θ ^ (2 * i) / ((2 * i).factorial : ℝ)
noncomputable def Ps (θ : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 8, (-1 : ℝ) ^ i * θ ^ (2 * i + 1) / ((2 * i + 1).factorial : ℝ)

open Complex in
theorem exp_split (θ : ℝ) (N : ℕ) :
    ∑ m ∈ Finset.range (2 * N), ((θ : ℂ) * I) ^ m / (m.factorial : ℂ) =
      ((∑ i ∈ Finset.range N, (-1 : ℝ) ^ i * θ ^ (2 * i) / ((2 * i).factorial : ℝ) : ℝ) : ℂ) +
      ((∑ i ∈ Finset.range N, (-1 : ℝ) ^ i * θ ^ (2 * i + 1) / ((2 * i + 1).factorial : ℝ) : ℝ) : ℂ) * I := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e2 : 2 * (N + 1) = 2 * N + 1 + 1 := by ring
    rw [e2, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ (n := N),
      Finset.sum_range_succ (n := N)]
    have h1 : ((θ : ℂ) * I) ^ (2 * N) = (((-1 : ℝ) ^ N * θ ^ (2 * N) : ℝ) : ℂ) := by
      rw [mul_pow, pow_mul I, I_sq]; push_cast; ring
    have h2 : ((θ : ℂ) * I) ^ (2 * N + 1) = (((-1 : ℝ) ^ N * θ ^ (2 * N + 1) : ℝ) : ℂ) * I := by
      rw [pow_succ, h1]; push_cast; ring
    rw [h1, h2]; push_cast; ring

/-- The remainders, from the bound on the series of exp at θ i. -/
theorem taylor (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    |Real.cos θ - Pc θ| ≤ θ ^ 16 * (17 / (20922789888000 * 16)) ∧
    |Real.sin θ - Ps θ| ≤ θ ^ 16 * (17 / (20922789888000 * 16)) := by
  have hx : ‖(θ : ℂ) * Complex.I‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]; exact h1
  have hb := Complex.exp_bound hx (n := 16) (by norm_num)
  rw [show (16 : ℕ) = 2 * 8 from rfl, exp_split θ 8, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin] at hb
  have hn : ‖(θ : ℂ) * Complex.I‖ = θ := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
  rw [hn] at hb
  have hf : ((Nat.succ 16 : ℕ) : ℝ) * ((Nat.factorial 16 : ℕ) * ((2 * 8 : ℕ) : ℝ))⁻¹ = 17 / (20922789888000 * 16) := by
    norm_num [Nat.factorial]
  rw [hf] at hb
  set z : ℂ := (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I - ((Pc θ : ℂ) + (Ps θ : ℂ) * Complex.I) with hz
  have hre : z.re = Real.cos θ - Pc θ := by simp [hz, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  have him : z.im = Real.sin θ - Ps θ := by simp [hz, Complex.sin_ofReal_re]
  refine ⟨?_, ?_⟩
  · rw [← hre]; exact (Complex.abs_re_le_norm z).trans hb
  · rw [← him]; exact (Complex.abs_im_le_norm z).trans hb

/-- Pc and Ps at a rational point a / b, as integers over 14! b^14 and 15! b^15. -/
def cInt (a b : ℤ) : ℤ :=
  87178291200 * b ^ 14 - 43589145600 * a ^ 2 * b ^ 12 + 3632428800 * a ^ 4 * b ^ 10 - 121080960 * a ^ 6 * b ^ 8
    + 2162160 * a ^ 8 * b ^ 6 - 24024 * a ^ 10 * b ^ 4 + 182 * a ^ 12 * b ^ 2 - a ^ 14
def sInt (a b : ℤ) : ℤ :=
  1307674368000 * a * b ^ 14 - 217945728000 * a ^ 3 * b ^ 12 + 10897286400 * a ^ 5 * b ^ 10
    - 259459200 * a ^ 7 * b ^ 8 + 3603600 * a ^ 9 * b ^ 6 - 32760 * a ^ 11 * b ^ 4 + 210 * a ^ 13 * b ^ 2 - a ^ 15

theorem Pc_rat (a b : ℤ) (hb : b ≠ 0) : Pc ((a : ℝ) / b) = (cInt a b : ℝ) / (87178291200 * (b : ℝ) ^ 14) := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  unfold Pc cInt
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  push_cast
  field_simp
  ring

theorem Ps_rat (a b : ℤ) (hb : b ≠ 0) : Ps ((a : ℝ) / b) = (sInt a b : ℝ) / (1307674368000 * (b : ℝ) ^ 15) := by
  have hb' : (b : ℝ) ≠ 0 := by exact_mod_cast hb
  unfold Ps sInt
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
  push_cast
  field_simp
  ring

/-- The point aK k / BB is π k / 256 with π cut to 20 decimals. -/
def aK (k : ℕ) : ℤ := 314159265358979323846 * k
def BB : ℤ := 256 * 10 ^ 20

/-- The tests that 2 ^ 24 times the polynomials lie within 0.4999 of COS k and of COS (128 - k). -/
def chkC (k : ℕ) : Bool :=
  decide (10000 * |2 ^ 24 * cInt (aK k) BB - COS k * (87178291200 * BB ^ 14)| ≤ 4999 * (87178291200 * BB ^ 14))
def chkS (k : ℕ) : Bool :=
  decide (10000 * |2 ^ 24 * sInt (aK k) BB - COS (128 - k) * (1307674368000 * BB ^ 15)| ≤
    4999 * (1307674368000 * BB ^ 15))

theorem cert : ∀ k < 65, chkC k = true ∧ chkS k = true := by decide +kernel

open Real

theorem BB_pos : (0 : ℝ) < (BB : ℝ) := by unfold BB; positivity

/-- The rational point and its distance to π k / 256. -/
theorem theta0 (k : ℕ) (hk : k < 65) :
    0 ≤ (aK k : ℝ) / BB ∧ (aK k : ℝ) / BB ≤ 1 ∧ |π * k / 256 - (aK k : ℝ) / BB| ≤ 1 / 10 ^ 20 := by
  have hk' : (k : ℝ) ≤ 64 := by exact_mod_cast (by omega : k ≤ 64)
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have e : (aK k : ℝ) / BB = 3.14159265358979323846 * k / 256 := by
    unfold aK BB; push_cast; field_simp; ring
  have p1 := pi_gt_d20
  have p2 := pi_lt_d20
  rw [e]
  refine ⟨by positivity, by nlinarith, ?_⟩
  rw [abs_le]
  constructor <;> nlinarith

/-- A test, read in the reals. -/
theorem chk_real {X D : ℤ} (hD : 0 < D) (h : 10000 * |X| ≤ 4999 * D) : |(X : ℝ) / D| ≤ 4999 / 10000 := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have h' : ((10000 * |X| : ℤ) : ℝ) ≤ ((4999 * D : ℤ) : ℝ) := by exact_mod_cast h
  push_cast at h'
  rw [abs_div, abs_of_pos hD', div_le_iff₀ hD']
  linarith

theorem taylor_num (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    θ ^ 16 * (17 / (20922789888000 * 16)) ≤ 17 / (20922789888000 * 16) := by
  have : θ ^ 16 ≤ 1 := pow_le_one₀ h0 h1
  have hp : (0 : ℝ) ≤ 17 / (20922789888000 * 16) := by positivity
  nlinarith

/-- The values for k ≤ 64, from the cosine. -/
theorem base_cos (k : ℕ) (hk : k < 65) : |2 ^ 24 * Real.cos (π * k / 256) - COS k| < 1 / 2 := by
  obtain ⟨h0, h1, hπ⟩ := theta0 k hk
  set θ := (aK k : ℝ) / BB with hθ
  have hc := (cert k hk).1
  simp only [chkC, decide_eq_true_eq] at hc
  have hD : (0 : ℤ) < 87178291200 * BB ^ 14 := by unfold BB; positivity
  have hr := chk_real hD hc
  have e : ((2 ^ 24 * cInt (aK k) BB - COS k * (87178291200 * BB ^ 14) : ℤ) : ℝ) / ((87178291200 * BB ^ 14 : ℤ) : ℝ)
      = 2 ^ 24 * Pc θ - COS k := by
    rw [hθ, Pc_rat _ _ (by unfold BB; positivity)]
    have : (0 : ℝ) < 87178291200 * (BB : ℝ) ^ 14 := by have := BB_pos; positivity
    have hB : (BB : ℝ) ≠ 0 := BB_pos.ne'
    push_cast
    field_simp
    ring
  rw [e] at hr
  have ht := (taylor θ h0 h1).1
  have hn := taylor_num θ h0 h1
  have hl := abs_cos_sub_cos_le (π * k / 256) θ
  have : |2 ^ 24 * Real.cos (π * k / 256) - COS k| ≤ 2 ^ 24 * |Real.cos (π * k / 256) - Real.cos θ|
      + 2 ^ 24 * |Real.cos θ - Pc θ| + |2 ^ 24 * Pc θ - COS k| := by
    have := abs_add_three (2 ^ 24 * (Real.cos (π * k / 256) - Real.cos θ)) (2 ^ 24 * (Real.cos θ - Pc θ))
      (2 ^ 24 * Pc θ - COS k)
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 24)] at this
    have e2 : 2 ^ 24 * (Real.cos (π * k / 256) - Real.cos θ) + 2 ^ 24 * (Real.cos θ - Pc θ) + (2 ^ 24 * Pc θ - COS k)
        = 2 ^ 24 * Real.cos (π * k / 256) - COS k := by ring
    rw [e2] at this
    exact this
  nlinarith [abs_nonneg (Real.cos (π * k / 256) - Real.cos θ)]

/-- The values at 128 - k for k ≤ 64, from the sine. -/
theorem base_sin (k : ℕ) (hk : k < 65) : |2 ^ 24 * Real.sin (π * k / 256) - COS (128 - k)| < 1 / 2 := by
  obtain ⟨h0, h1, hπ⟩ := theta0 k hk
  set θ := (aK k : ℝ) / BB with hθ
  have hc := (cert k hk).2
  simp only [chkS, decide_eq_true_eq] at hc
  have hD : (0 : ℤ) < 1307674368000 * BB ^ 15 := by unfold BB; positivity
  have hr := chk_real hD hc
  have e : ((2 ^ 24 * sInt (aK k) BB - COS (128 - k) * (1307674368000 * BB ^ 15) : ℤ) : ℝ) /
      ((1307674368000 * BB ^ 15 : ℤ) : ℝ) = 2 ^ 24 * Ps θ - COS (128 - k) := by
    rw [hθ, Ps_rat _ _ (by unfold BB; positivity)]
    have : (0 : ℝ) < 1307674368000 * (BB : ℝ) ^ 15 := by have := BB_pos; positivity
    have hB : (BB : ℝ) ≠ 0 := BB_pos.ne'
    push_cast
    field_simp
    ring
  rw [e] at hr
  have ht := (taylor θ h0 h1).2
  have hn := taylor_num θ h0 h1
  have hl := abs_sin_sub_sin_le (π * k / 256) θ
  have : |2 ^ 24 * Real.sin (π * k / 256) - COS (128 - k)| ≤ 2 ^ 24 * |Real.sin (π * k / 256) - Real.sin θ|
      + 2 ^ 24 * |Real.sin θ - Ps θ| + |2 ^ 24 * Ps θ - COS (128 - k)| := by
    have := abs_add_three (2 ^ 24 * (Real.sin (π * k / 256) - Real.sin θ)) (2 ^ 24 * (Real.sin θ - Ps θ))
      (2 ^ 24 * Ps θ - COS (128 - k))
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 24)] at this
    have e2 : 2 ^ 24 * (Real.sin (π * k / 256) - Real.sin θ) + 2 ^ 24 * (Real.sin θ - Ps θ) +
        (2 ^ 24 * Ps θ - COS (128 - k))
        = 2 ^ 24 * Real.sin (π * k / 256) - COS (128 - k) := by ring
    rw [e2] at this
    exact this
  nlinarith [abs_nonneg (Real.sin (π * k / 256) - Real.sin θ)]

/-- The symmetries of the list. -/
theorem COS_sym1 : ∀ k < 129, COS (256 - k) = - COS k := by decide +kernel
theorem COS_sym2 : ∀ k < 257, 0 < k → COS (512 - k) = COS k := by decide +kernel

theorem base128 (k : ℕ) (hk : k ≤ 128) : |2 ^ 24 * Real.cos (π * k / 256) - COS k| < 1 / 2 := by
  by_cases h : k < 65
  · exact base_cos k h
  · have h' := base_sin (128 - k) (by omega)
    rw [show 128 - (128 - k) = k by omega] at h'
    have e : Real.cos (π * k / 256) = Real.sin (π * ((128 - k : ℕ) : ℝ) / 256) := by
      rw [Nat.cast_sub (by omega), ← Real.cos_pi_div_two_sub]
      congr 1; push_cast; ring
    rw [e]; exact h'

/-- Each value lies within 1/2 of 2 ^ 24 cos (π k / 256). -/
theorem entry_bound (k : ℕ) (hk : k < 512) : |(COS k : ℝ) - 2 ^ 24 * Real.cos (π * k / 256)| < 1 / 2 := by
  rw [abs_sub_comm]
  have h256 : ∀ m : ℕ, m ≤ 256 → |2 ^ 24 * Real.cos (π * m / 256) - COS m| < 1 / 2 := by
    intro m hm
    by_cases h : m ≤ 128
    · exact base128 m h
    · have b := base128 (256 - m) (by omega)
      have s := COS_sym1 (256 - m) (by omega)
      rw [show 256 - (256 - m) = m by omega] at s
      have e : Real.cos (π * m / 256) = - Real.cos (π * ((256 - m : ℕ) : ℝ) / 256) := by
        rw [Nat.cast_sub (by omega), show π * ((256 : ℕ) - (m : ℝ)) / 256 = π - π * m / 256 by push_cast; ring,
          Real.cos_pi_sub, neg_neg]
      rw [e, s]
      push_cast
      rw [show 2 ^ 24 * -Real.cos (π * ((256 - m : ℕ) : ℝ) / 256) - -(COS (256 - m) : ℝ) =
        -(2 ^ 24 * Real.cos (π * ((256 - m : ℕ) : ℝ) / 256) - COS (256 - m)) by ring, abs_neg]
      exact b
  by_cases h : k ≤ 256
  · exact h256 k h
  · have b := h256 (512 - k) (by omega)
    have s := COS_sym2 (512 - k) (by omega) (by omega)
    rw [show 512 - (512 - k) = k by omega] at s
    have e : Real.cos (π * k / 256) = Real.cos (π * ((512 - k : ℕ) : ℝ) / 256) := by
      rw [Nat.cast_sub (by omega), show π * ((512 : ℕ) - (k : ℝ)) / 256 = -(π * k / 256) + 2 * π by
        push_cast; ring, Real.cos_add_two_pi, Real.cos_neg]
    rw [e, s]
    exact b

/-- Control: the same test fails when the value at 1 is off by one. -/
example : ¬ (10000 * |2 ^ 24 * cInt (aK 1) BB - (COS 1 + 1) * (87178291200 * BB ^ 14)| ≤
    4999 * (87178291200 * BB ^ 14)) := by decide +kernel

/-- The cosine that the filter reads is the list's value at k modulo 512. -/
theorem cosine_eq (k : ℕ) : cosine k = COS (k % 512) := by
  have h := entry_bound (k % 512) (Nat.mod_lt _ (by norm_num))
  have e : Real.cos (π * k / 256) = Real.cos (π * ((k % 512 : ℕ) : ℝ) / 256) := by
    rw [← Real.cos_add_nat_mul_two_pi (π * ((k % 512 : ℕ) : ℝ) / 256) (k / 512)]
    congr 1
    have : (k : ℝ) = (k % 512 : ℕ) + 512 * (k / 512 : ℕ) := by exact_mod_cast (Nat.mod_add_div k 512).symm
    generalize ((k % 512 : ℕ) : ℝ) = a, ((k / 512 : ℕ) : ℝ) = b at this ⊢
    rw [this]; ring
  unfold cosine
  rw [e, round_eq, Int.floor_eq_iff]
  rw [abs_lt] at h
  constructor <;> linarith [h.1, h.2]
/-- The filter's sum of squares, read from the list. -/
theorem squareAtRoot_eq (j : Fin 128) (f : Fin 256 → ℤ) : squareAtRoot j f = Common.square
    ![∑ k, f k * COS (k * (2 * j + 1) % 512), ∑ k, f k * COS ((k * (2 * j + 1) + 384) % 512)] := by
  simp only [squareAtRoot, cosine_eq]

end Graupel.Literals.Cosine
