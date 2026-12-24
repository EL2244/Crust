import Graupel.Adaptive.Proof.Smooth
/-! # One draw from the table is at most 1 + 2^-102.8 times the discrete Gaussian at each value -/
noncomputable section
namespace Graupel.Adaptive.Table
open Classical Finset Real Common Common.Gauss
open scoped ENNReal
variable {s : ℝ} {K n : ℕ}

def num (v : Fin n → Fin 256) : ℕ := ∑ i, (v i).val * 256 ^ i.val
theorem num_eq (v : Fin n → Fin 256) : num v = finFunctionFinEquiv v := (finFunctionFinEquiv_apply v).symm
theorem num_lt (v : Fin n → Fin 256) : num v < 256 ^ n := by
  rw [num_eq]; exact (finFunctionFinEquiv v).2
theorem num_inj : Function.Injective (num (n := n)) := fun v v' h =>
  finFunctionFinEquiv.injective (Fin.ext (by rw [← num_eq, ← num_eq, h]))

/-- A function of the integer that n uniform bytes spell takes a value with the share of its preimages. -/
theorem bytes_apply {α : Type} (f : ℕ → α) (y : α) :
    (unif (Fin n → Fin 256)).map (fun v => f (num v)) y = .ofReal (#{x ∈ range (256 ^ n) | f x = y} / 256 ^ n) := by
  have hc : #{v : Fin n → Fin 256 | y = f (num v)} = #{x ∈ range (256 ^ n) | f x = y} := by
    refine card_bij (fun v _ => num v) (fun v hv => ?_) (fun a _ b _ h => num_inj h) fun x hx => ?_
    · exact mem_filter.2 ⟨mem_range.2 (num_lt v), (mem_filter.1 hv).2.symm⟩
    · obtain ⟨h1, h2⟩ := mem_filter.1 hx
      have e : num (finFunctionFinEquiv.symm ⟨x, mem_range.1 h1⟩ : Fin n → Fin 256) = x := by
        rw [num_eq, Equiv.apply_symm_apply]
      exact ⟨_, mem_filter.2 ⟨mem_univ _, by rw [e, h2]⟩, e⟩
  rw [PMF.map_apply, tsum_fintype, ← sum_filter, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast,
    ← hc, ENNReal.ofReal_pow (by norm_num)]
  simp [div_eq_mul_inv]

theorem c_anti {j k : ℕ} (h : j ≤ k) : tableEntry s K n k ≤ tableEntry s K n j := sum_le_sum_of_subset (Icc_subset_Icc_left h)
theorem c_succ {k : ℕ} (h : k ≤ K) : tableEntry s K n k = tableCount s K n k + tableEntry s K n (k + 1) := by
  unfold tableEntry; rw [← Finset.insert_Icc_add_one_left_eq_Icc h, sum_insert (by simp)]
def sizeOf (s : ℝ) (K n u : ℕ) : ℕ := #{k ∈ Icc 1 K | u < tableEntry s K n k}
theorem size_le (u : ℕ) : sizeOf s K n u ≤ K := (card_filter_le _ _).trans (by simp)
theorem size_low (u : ℕ) : tableEntry s K n (sizeOf s K n u + 1) ≤ u := by
  by_contra h
  rw [not_le] at h
  have hk : sizeOf s K n u + 1 ≤ K := by
    by_contra h'
    have : tableEntry s K n (sizeOf s K n u + 1) = 0 := by unfold tableEntry; rw [Icc_eq_empty (by omega), sum_empty]
    omega
  have : Icc 1 (sizeOf s K n u + 1) ⊆ {k ∈ Icc 1 K | u < tableEntry s K n k} := fun j hj => by
    rw [mem_Icc] at hj
    exact mem_filter.2 ⟨mem_Icc.2 ⟨hj.1, by omega⟩, h.trans_le (c_anti hj.2)⟩
  have := card_le_card this
  rw [Nat.card_Icc] at this; unfold sizeOf at *; omega
theorem size_high (u : ℕ) (h0 : sizeOf s K n u ≠ 0) : u < tableEntry s K n (sizeOf s K n u) := by
  by_contra h
  rw [not_lt] at h
  have : {k ∈ Icc 1 K | u < tableEntry s K n k} ⊆ Icc 1 (sizeOf s K n u - 1) := fun j hj => by
    obtain ⟨hj, hu⟩ := mem_filter.1 hj
    rw [mem_Icc] at hj ⊢
    refine ⟨hj.1, ?_⟩
    by_contra h'
    have := c_anti (s := s) (K := K) (n := n) (show sizeOf s K n u ≤ j by omega); omega
  have := card_le_card this
  rw [Nat.card_Icc] at this; unfold sizeOf at *; omega

def signed (s : ℝ) (K n x : ℕ) : ℤ := if x % 2 = 1 then -(sizeOf s K n (x / 2) : ℤ) else sizeOf s K n (x / 2)
theorem draw_apply (z : ℤ) :
    tableDraw s K n z = .ofReal (#{x ∈ range (256 ^ n) | signed s K n x = z} / 256 ^ n) := by
  have : tableDraw s K n = (unif (Fin n → Fin 256)).map fun v => signed s K n (num v) := rfl
  rw [this, bytes_apply]; congr

/-- The integers that give the value 0 are those from 2 c_1 on. -/
theorem draw_zero : tableDraw s K n 0 = .ofReal ((256 ^ n - 2 * tableEntry s K n 1 : ℕ) / 256 ^ n) := by
  rw [draw_apply, ← Nat.card_Ico]; congr 4
  ext x
  rw [mem_filter, mem_range, mem_Ico, and_comm]
  refine and_congr_left fun _ => ⟨fun h => ?_, fun h => ?_⟩
  · have h0 : sizeOf s K n (x / 2) = 0 := by unfold signed at h; split_ifs at h <;> omega
    have := size_low (s := s) (K := K) (n := n) (x / 2)
    rw [h0, zero_add] at this; omega
  · have h0 : sizeOf s K n (x / 2) = 0 := by
      by_contra h0
      have := (size_high _ h0).trans_le (c_anti (show 1 ≤ sizeOf s K n (x / 2) by omega)); omega
    unfold signed; rw [h0]; simp

theorem draw_ne {z : ℤ} (hz : z ≠ 0) :
    tableDraw s K n z ≤ .ofReal ((if z.natAbs ≤ K then tableCount s K n z.natAbs else 0 : ℕ) / 256 ^ n) := by
  have key : ∀ x, signed s K n x = z →
      sizeOf s K n (x / 2) = z.natAbs ∧ x = 2 * (x / 2) + if z < 0 then 1 else 0 := by
    intro x h; unfold signed at h
    split_ifs at h ⊢ <;> omega
  rw [draw_apply]
  refine ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (Nat.cast_le.2 ?_) (by positivity))
  split_ifs with hk
  · refine (card_le_card (t := (Ico (tableEntry s K n (z.natAbs + 1)) (tableEntry s K n z.natAbs)).image
      fun u => 2 * u + if z < 0 then 1 else 0) fun x hx => ?_).trans (card_image_le.trans ?_)
    · obtain ⟨h1, h2⟩ := key x (mem_filter.1 hx).2
      have a := size_low (s := s) (K := K) (n := n) (x / 2)
      have b := size_high (s := s) (K := K) (n := n) (x / 2) (by omega)
      rw [h1] at a b
      exact mem_image.2 ⟨x / 2, mem_Ico.2 ⟨a, b⟩, h2.symm⟩
    · rw [Nat.card_Ico, c_succ hk]; omega
  · refine (card_eq_zero.2 (eq_empty_of_forall_notMem fun x hx => ?_)).le
    have := (key x (mem_filter.1 hx).2).1; have := size_le (s := s) (K := K) (n := n) (x / 2); omega

theorem r_pos (k : ℕ) : 0 < gaussWeight s k := exp_pos _
theorem r_zero : gaussWeight s 0 = 1 := by simp [gaussWeight]
theorem rho_eq (z : ℤ) : rho s (z - 0) = gaussWeight s z.natAbs := by
  unfold rho gaussWeight; congr 1
  rw [Nat.cast_natAbs, Int.cast_abs, sq_abs, sub_zero]
theorem one_le_Z : 1 ≤ gaussMass s K := le_add_of_nonneg_right (mul_nonneg zero_le_two (sum_nonneg fun k _ => (r_pos k).le))
theorem summable_r (hs : 0 < s) : Summable fun k : ℕ => gaussWeight s k := by
  have h := summable_rho hs 0
  simp only [rho_eq] at h
  simpa [Function.comp_def] using h.comp_injective (Nat.cast_injective (R := ℤ))

/-- The whole mass θ is Z plus twice the weights above K. -/
theorem theta_eq (hs : 0 < s) : theta s 0 = gaussMass s K + 2 * ∑' j : ℕ, gaussWeight s (j + (K + 1)) := by
  simp only [theta, rho_eq]
  have h1 := summable_r hs
  have h2 : Summable fun k : ℕ => gaussWeight s (k + 1) := (summable_nat_add_iff 1).2 h1
  have e : ∀ k : ℕ, (-((k : ℤ) + 1)).natAbs = k + 1 := fun k => by omega
  rw [tsum_of_nat_of_neg_add_one (by simpa using h1) (by simpa only [e] using h2)]
  simp only [e, Int.natAbs_natCast]
  rw [h1.tsum_eq_zero_add, ← h2.sum_add_tsum_nat_add K]
  have z : ∑ i ∈ range K, gaussWeight s (i + 1) = ∑ k ∈ Icc 1 K, gaussWeight s k := by
    rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]; simp [add_comm]
  rw [z, r_zero]; simp only [add_assoc]; unfold gaussMass; ring

theorem ratio_lt (hs : 0 < s) : exp (-(2 * K + 3) / (2 * s ^ 2)) < 1 :=
  (exp_lt_exp.2 (div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity))).trans_eq exp_zero

theorem tail_le (hs : 0 < s) :
    ∑' j : ℕ, gaussWeight s (j + (K + 1)) ≤ gaussWeight s (K + 1) / (1 - exp (-(2 * K + 3) / (2 * s ^ 2))) := by
  have hg := (hasSum_geometric_of_lt_one (exp_pos _).le (ratio_lt (K := K) hs)).mul_left (gaussWeight s (K + 1))
  rw [div_eq_mul_inv, ← hg.tsum_eq]
  refine ((summable_nat_add_iff (K + 1)).2 (summable_r hs)).tsum_le_tsum (fun j => ?_) hg.summable
  rw [← exp_nat_mul, gaussWeight, gaussWeight, ← exp_add, ← mul_div_assoc, ← add_div]
  refine exp_le_exp.2 (div_le_div_of_nonneg_right ?_ (by positivity))
  have : (j : ℝ) ≤ j ^ 2 := by exact_mod_cast Nat.le_self_pow (by norm_num) j
  push_cast; nlinarith

/-- The mass at 0 lies between 1/Z and 1/Z + 2K/256^n. -/
theorem zero_mem : 1 / gaussMass s K ≤ (256 ^ n - 2 * tableEntry s K n 1 : ℕ) / (256 : ℝ) ^ n ∧
    (256 ^ n - 2 * tableEntry s K n 1 : ℕ) / (256 : ℝ) ^ n ≤ 1 / gaussMass s K + 2 * K / 256 ^ n := by
  have hZ := one_le_Z (s := s) (K := K)
  have hs : (∑ k ∈ Icc 1 K, gaussWeight s k) = (gaussMass s K - 1) / 2 := by unfold gaussMass; ring
  have e : 256 ^ n * ((gaussMass s K - 1) / 2) / gaussMass s K = 256 ^ n / 2 - 256 ^ n / 2 * (1 / gaussMass s K) := by field_simp
  have lo : 256 ^ n * (∑ k ∈ Icc 1 K, gaussWeight s k) / gaussMass s K - K ≤ tableEntry s K n 1 := by
    unfold tableEntry; push_cast
    rw [mul_sum, sum_div, show (K : ℝ) = ∑ _k ∈ Icc 1 K, (1 : ℝ) by simp, ← sum_sub_distrib]
    exact sum_le_sum fun k _ => (Nat.sub_one_lt_floor _).le
  have hi : tableEntry s K n 1 ≤ 256 ^ n * (∑ k ∈ Icc 1 K, gaussWeight s k) / gaussMass s K := by
    unfold tableEntry; push_cast
    rw [mul_sum, sum_div]
    exact sum_le_sum fun k _ => Nat.floor_le (by have := r_pos (s := s) k; positivity)
  rw [hs, e] at lo hi
  have z0 : 0 < 1 / gaussMass s K := by positivity
  have p0 : (0 : ℝ) < 256 ^ n := by positivity
  have h : 2 * tableEntry s K n 1 ≤ 256 ^ n := by
    have : (2 * tableEntry s K n 1 : ℝ) ≤ 256 ^ n := by nlinarith
    exact_mod_cast this
  rw [Nat.cast_sub h, le_div_iff₀ p0, div_le_iff₀ p0, add_mul, div_mul_cancel₀ _ p0.ne']
  push_cast; constructor <;> linarith

/-- The factor of one draw. The first part pays for the sizes above K, and the second for the rounding of the counts. -/
def D (s : ℝ) (K n : ℕ) : ℝ := (1 + 2 * gaussWeight s (K + 1) / (1 - exp (-(2 * K + 3) / (2 * s ^ 2))) / gaussMass s K) *
  (1 + 2 * K * gaussMass s K / 256 ^ n)
theorem draw_near (hs : 0 < s) : RatioLe (.ofReal (D s K n)) (tableDraw s K n) (gauss s 0) := by
  intro z
  have hZ := one_le_Z (s := s) (K := K)
  have ht := theta_pos hs 0
  have hρ := sub_pos.2 (ratio_lt (K := K) hs)
  have hr := r_pos (s := s) (K + 1)
  set A := 1 + 2 * gaussWeight s (K + 1) / (1 - exp (-(2 * K + 3) / (2 * s ^ 2))) / gaussMass s K
  have hA : 1 / gaussMass s K ≤ A / theta s 0 := by
    rw [div_le_div_iff₀ (by linarith) ht, one_mul, theta_eq (K := K) hs, add_mul, one_mul,
      div_mul_cancel₀ _ (by linarith), mul_div_assoc]
    linarith [tail_le (K := K) hs]
  have A0 : 0 ≤ A := by positivity
  have B1 : 1 ≤ 1 + 2 * K * gaussMass s K / 256 ^ n := le_add_of_nonneg_right (by positivity)
  rw [gauss_apply hs.ne', rho_eq, ← ENNReal.ofReal_mul (by unfold D; positivity)]
  by_cases hz : z = 0
  · subst hz
    rw [draw_zero, Int.natAbs_zero, r_zero]
    refine ENNReal.ofReal_le_ofReal (zero_mem.2.trans ?_)
    calc _ = 1 / gaussMass s K * (1 + 2 * K * gaussMass s K / 256 ^ n) := by field_simp
      _ ≤ A / theta s 0 * (1 + 2 * K * gaussMass s K / 256 ^ n) := by gcongr
      _ = _ := by unfold D; ring
  · refine (draw_ne hz).trans (ENNReal.ofReal_le_ofReal ?_)
    have hr := r_pos (s := s) z.natAbs
    split_ifs
    · have : (tableCount s K n z.natAbs : ℝ) ≤ 256 ^ n * gaussWeight s z.natAbs / gaussMass s K := Nat.floor_le (by positivity)
      calc _ ≤ gaussWeight s z.natAbs * (1 / gaussMass s K) * 1 := by
            rw [div_le_iff₀ (by positivity)]; exact this.trans_eq (by ring)
        _ ≤ gaussWeight s z.natAbs * (A / theta s 0) * (1 + 2 * K * gaussMass s K / 256 ^ n) := by gcongr
        _ = _ := by unfold D; ring
    · rw [Nat.cast_zero, zero_div]; unfold D; positivity

theorem D_le : D 13.2 155 16 ≤ 1 + 1.1 / 2 ^ 103 := by
  have d := delta_wide (s := 13.2) (by norm_num)
  have q : √(2 * π) ≤ 2.51 := sqrt_le_iff.2 ⟨by norm_num, by nlinarith [pi_lt_d2]⟩
  have q' : 2.5 ≤ √(2 * π) := le_sqrt_of_sq_le (by nlinarith [pi_gt_d2])
  have t := theta_mem (a := 13.2) (s := 13.2) (by norm_num) le_rfl 0
  have d0 := delta_nonneg 13.2
  have a : gaussWeight 13.2 (155 + 1) ≤ 1 / 2 ^ 100 := by
    rw [gaussWeight, neg_div, exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num), one_div, inv_inv,
      show (2 : ℝ) ^ 100 = exp ((100 : ℕ) * log 2) by rw [exp_nat_mul, exp_log two_pos]]
    exact exp_le_exp.2 (by push_cast; linarith [log_two_lt_d9])
  have b : exp (-(2 * (155 : ℕ) + 3) / (2 * 13.2 ^ 2)) ≤ 0.53 := by
    rw [neg_div, exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    exact le_trans (by norm_num) (add_one_le_exp _)
  have w0 := r_pos (s := 13.2) (155 + 1)
  have c : gaussWeight 13.2 (155 + 1) / (1 - exp (-(2 * (155 : ℕ) + 3) / (2 * 13.2 ^ 2))) ≤ 1 / 2 ^ 100 / (1 - 0.53) := by
    gcongr
  have e := theta_eq (s := 13.2) (K := 155) (by norm_num)
  have l := tail_le (s := 13.2) (K := 155) (by norm_num)
  have n0 : 0 ≤ ∑' j : ℕ, gaussWeight 13.2 (j + (155 + 1)) := tsum_nonneg fun j => (r_pos _).le
  have lo : 32.9 ≤ gaussMass 13.2 155 := by nlinarith [t.1]
  have hi : gaussMass 13.2 155 ≤ 34 := by nlinarith [t.2]
  have c0 : 0 ≤ gaussWeight 13.2 (155 + 1) / (1 - exp (-(2 * (155 : ℕ) + 3) / (2 * 13.2 ^ 2))) := div_nonneg w0.le (by linarith)
  rw [D, mul_div_assoc 2]
  calc _ ≤ (1 + 2 * (1 / 2 ^ 100 / (1 - 0.53)) / 32.9) * (1 + 2 * (155 : ℕ) * 34 / 256 ^ 16 : ℝ) := by gcongr
    _ ≤ _ := by norm_num

end Graupel.Adaptive.Table
