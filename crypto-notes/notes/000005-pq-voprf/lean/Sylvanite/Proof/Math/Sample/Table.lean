import Sylvanite.Proof.Math.Sample.Defs
import Sylvanite.Proof.Math.Sample.TableCheck
/-! The base sampler is dominated pointwise by the discrete Gaussian of width `s0`. -/
namespace Sylvanite.Sample

open scoped ENNReal
open Sylvanite.Privacy Sylvanite.Spec.Sample Real

theorem log_base_bounds : 0.001465917 < log (2048 / 2045) ∧ log (2048 / 2045) < 0.001465918 := by
  have h := abs_log_sub_add_sum_range_le (x := 3 / 2048) (by norm_num) 3
  have e : log (2048 / 2045) = -log (1 - 3 / 2048) := by rw [← log_inv]; norm_num
  rw [abs_le] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num at h e ⊢
  constructor <;> linarith [h.1, h.2]

theorem log_base_pos : 0 < log (2048 / 2045) := by linarith [log_base_bounds.1]

theorem s0_sq : s0 ^ 2 = π / log (2048 / 2045) :=
  sq_sqrt (div_pos pi_pos log_base_pos).le

theorem s0_pos : 0 < s0 := sqrt_pos.2 (div_pos pi_pos log_base_pos)

theorem s0_sq_bounds : 2143.08 < s0 ^ 2 ∧ s0 ^ 2 < 2143.10 := by
  rw [s0_sq, lt_div_iff₀ log_base_pos, div_lt_iff₀ log_base_pos]
  constructor <;> linarith [log_base_bounds.1, log_base_bounds.2, pi_gt_d6, pi_lt_d6]

theorem exp_s0 (k : ℕ) : exp (-π * (k / s0 ^ 2)) = (2045 / 2048) ^ k := by
  have hπ := pi_pos.ne'
  have hl := log_base_pos.ne'
  have : -π * (k / s0 ^ 2) = k * log (2045 / 2048) := by
    have e : log (2045 / 2048) = -log (2048 / 2045) := by rw [← log_inv]; norm_num
    rw [s0_sq, e]; field_simp
  rw [this, exp_nat_mul, exp_log (by norm_num)]

theorem exp_s0_int (x : ℤ) :
    exp (-π * ((x : ℝ) ^ 2 / s0 ^ 2)) = (2045 / 2048) ^ (x.natAbs * x.natAbs) := by
  rw [← exp_s0]; congr 3; push_cast; rw [Nat.cast_natAbs, Int.cast_abs, abs_mul_abs_self, sq]

theorem rho_s0 (x : ℤ) :
    rho ((x : ℝ) ^ 2 / s0 ^ 2) = ENNReal.ofReal ((2045 / 2048) ^ (x.natAbs * x.natAbs)) := by
  rw [rho, exp_s0_int]

theorem fastMag_le (u : ℕ) : fastMag u ≤ 96 := fast_length ▸ List.countP_le_length
theorem count_bounds {T : List ℕ} (hT : T.Pairwise (· ≤ ·)) {u M : ℕ} (hu : u < M) :
    (0 :: T).getD (T.countP (· ≤ u)) 0 ≤ u ∧ u < (T ++ [M]).getD (T.countP (· ≤ u)) 0 := by
  induction T with
  | nil => simpa using hu
  | cons a T ih =>
    rw [List.pairwise_cons] at hT
    obtain ⟨h1, h2⟩ := ih hT.2
    by_cases ha : a ≤ u
    · rw [List.countP_cons_of_pos (by simpa using ha)]
      refine ⟨?_, by simpa using h2⟩
      generalize T.countP _ = j at h1
      cases j with
      | zero => simpa using ha
      | succ j => simpa using h1
    · have : (a :: T).countP (· ≤ u) = 0 := by
        rw [List.countP_eq_zero]
        intro t ht
        rcases List.mem_cons.1 ht with rfl | ht
        · simpa using ha
        · have := hT.1 t ht; simp; omega
      rw [this]; simpa using ha

theorem Pr_uniform_fin (M : ℕ) [NeZero M] (P : ℕ → Prop) [DecidablePred P] :
    Pr (PMF.uniformOfFintype (Fin M)) (fun u => P u) = ((Finset.range M).filter P).card / M := by
  rw [Pr_eq_tsum, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin]
  have h := Fin.sum_univ_eq_sum_range (fun u => if P u then (M : ℝ≥0∞)⁻¹ else 0) M
  rw [← Finset.sum_filter (s := Finset.range M), Finset.sum_const, nsmul_eq_mul,
    ← div_eq_mul_inv] at h
  rw [← h]

theorem pool_prob (j : ℕ) : Pr poolLaw (· = j) ≤ gap slowTable (2 ^ 127) j / 2 ^ 127 := by
  rw [poolLaw, Pr_map, Pr_uniform_fin (2 ^ 127) (slowMag · = j), Nat.cast_pow, Nat.cast_ofNat]
  gcongr
  rw [gap, ← Nat.card_Ico]
  refine Finset.card_le_card fun u hu => ?_
  rw [Finset.mem_filter, Finset.mem_range] at hu
  rw [Finset.mem_Ico, ← hu.2]
  exact count_bounds slow_sorted hu.1

/-- The low bit of `x` allows the sign of `v`. -/
def SignOk (v : ℤ) (x : ℕ) : Prop := (0 < v → x % 2 = 0) ∧ (v < 0 → x % 2 = 1)

theorem half_prob (v : ℤ) (j : ℕ) :
    Pr halfLaw (fun x => SignOk v x ∧ fastMag (x / 2) = j) ≤
      ((if v.natAbs = 0 then 2 else 1) * gap fastTable (2 ^ 31) j : ℕ) / 2 ^ 32 := by
  classical
  rw [halfLaw, Pr_map, Pr_uniform_fin (2 ^ 32) (fun x => SignOk v x ∧ fastMag (x / 2) = j),
    Nat.cast_pow, Nat.cast_ofNat]
  gcongr
  have key : ∀ x ∈ (Finset.range (2 ^ 32)).filter (fun x => SignOk v x ∧ fastMag (x / 2) = j),
      (0 :: fastTable).getD j 0 ≤ x / 2 ∧ x / 2 < (fastTable ++ [2 ^ 31]).getD j 0 := fun x hx => by
    rw [Finset.mem_filter, Finset.mem_range] at hx
    rw [← hx.2.2]
    exact count_bounds fast_sorted (by omega)
  rw [gap]
  generalize (0 :: fastTable).getD j 0 = lo at key ⊢
  generalize (fastTable ++ [2 ^ 31]).getD j 0 = hi at key ⊢
  split_ifs with hv
  · rw [Nat.mul_sub, ← Nat.card_Ico]
    refine Finset.card_le_card fun x hx => ?_
    have := key x hx
    rw [Finset.mem_Ico]; omega
  · rw [one_mul, ← Nat.card_Ico]
    refine Finset.card_le_card_of_injOn (· / 2) (fun x hx => ?_) fun x hx y hy h => ?_
    · simpa using key x hx
    · have hx := (Finset.mem_filter.1 hx).2.1
      have hy := (Finset.mem_filter.1 hy).2.1
      simp only [SignOk] at hx hy h
      omega

theorem signed_eq {x m : ℕ} {v : ℤ} (h : signed x m = v) : m = v.natAbs ∧ SignOk v x := by
  unfold signed at h; unfold SignOk
  split_ifs at h <;> omega

open Classical in
theorem base1_le (v : ℤ) : base1 v ≤ massUp v.natAbs / 2 ^ 159 := by
  set j := v.natAbs with hj
  set b : ℝ≥0∞ := gap slowTable (2 ^ 127) j / 2 ^ 127 with hb
  have inner : ∀ x, (poolLaw.map fun r =>
      signed x (if fastMag (x / 2) = 96 then r else fastMag (x / 2))) v ≤
      (if (SignOk v x ∧ fastMag (x / 2) = j) ∧ j < 96 then 1 else 0) +
        (if SignOk v x ∧ fastMag (x / 2) = 96 then 1 else 0) * b := fun x => by
    rw [← PMF.toOuterMeasure_apply_singleton]
    change Pr _ (· = v) ≤ _
    rw [Pr_map]
    by_cases h96 : fastMag (x / 2) = 96
    · by_cases hs : SignOk v x
      · rw [if_pos (show SignOk v x ∧ _ from ⟨hs, h96⟩), one_mul]
        refine le_add_left ((Pr_mono _ fun r _ hr => ?_).trans (pool_prob j))
        rw [if_pos h96] at hr; exact (signed_eq hr).1
      · refine (Pr_mono _ (F := fun _ => False) fun r _ hr => hs (signed_eq hr).2).trans ?_
        rw [Pr_false]; exact zero_le
    · by_cases hc : (SignOk v x ∧ fastMag (x / 2) = j) ∧ j < 96
      · rw [if_pos hc]; exact le_add_right (Pr_le_one _ _)
      · refine (Pr_mono _ (F := fun _ => False) fun r _ hr => hc ?_).trans ?_
        · rw [if_neg h96] at hr
          have := signed_eq hr; have := fastMag_le (x / 2)
          exact ⟨⟨‹_ ∧ SignOk v x›.2, by omega⟩, by omega⟩
        · rw [Pr_false]; exact zero_le
  have h1 : Pr halfLaw (fun x => (SignOk v x ∧ fastMag (x / 2) = j) ∧ j < 96) ≤
      ((if j = 0 then 2 else 1) * (if j < 96 then gap fastTable (2 ^ 31) j else 0) : ℕ) / 2 ^ 32 := by
    by_cases h : j < 96
    · simpa only [h, and_true, if_true] using half_prob v j
    · simp only [h, and_false, Pr_false]; exact zero_le
  have h2 := half_prob v 96
  rw [show gap fastTable (2 ^ 31) 96 = 549 by decide +kernel, ← hj] at h2
  calc base1 v ≤ ∑' x, halfLaw x * ((if (SignOk v x ∧ fastMag (x / 2) = j) ∧ j < 96 then 1 else 0) +
        (if SignOk v x ∧ fastMag (x / 2) = 96 then 1 else 0) * b) := by
        rw [base1, PMF.bind_apply]
        exact ENNReal.tsum_le_tsum fun x => by gcongr; exact inner x
    _ = Pr halfLaw (fun x => (SignOk v x ∧ fastMag (x / 2) = j) ∧ j < 96) +
        Pr halfLaw (fun x => SignOk v x ∧ fastMag (x / 2) = 96) * b := by
        rw [Pr_eq_tsum, Pr_eq_tsum, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_add]
        refine tsum_congr fun x => ?_
        rw [mul_add, ← mul_assoc]; congr <;> split_ifs <;> simp
    _ ≤ _ := add_le_add h1 (mul_le_mul_left h2 b)
    _ = _ := by
        rw [hb, massUp]
        generalize (if j = 0 then 2 else 1 : ℕ) = m
        generalize (if j < 96 then gap fastTable (2 ^ 31) j else 0 : ℕ) = A
        generalize gap slowTable (2 ^ 127) j = B
        rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness),
          ENNReal.toReal_add (by finiteness) (by finiteness)]
        simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_pow,
          ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
        push_cast; field_simp; ring

theorem massUp_eq_zero {j : ℕ} (hj : 255 < j) : massUp j = 0 := by
  have : (slowTable ++ [2 ^ 127]).getD j 0 = 0 :=
    List.getD_eq_default _ _ (by simp [slow_length]; omega)
  rw [massUp, if_neg (show ¬ j < 96 by omega), gap, this]; simp

theorem weight_le (j : ℕ) : (2045 / 2048 : ℝ) ^ (j * j) ≤ weightUp j / 2 ^ 200 := by
  have h := Nat.lt_div_mul_add (a := 2045 ^ (j * j) * 2 ^ 200) (b := 2048 ^ (j * j)) (by positivity)
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity), weightUp]
  rw [← Nat.succ_mul] at h
  exact_mod_cast h.le

theorem tail_le {e : ℕ → ℕ} {K : ℕ} (hs : Summable fun n => (2045 / 2048 : ℝ) ^ e n)
    (he : ∀ n, K + n ≤ e n) (hK : 2 * 2048 * 2045 ^ K * 2 ^ 128 ≤ 3 * 2048 ^ K) :
    ∑' n, (2045 / 2048 : ℝ) ^ e n ≤ 1 / 2 ^ 129 := by
  have hq := (hasSum_geometric_of_lt_one (r := (2045 / 2048 : ℝ)) (by norm_num)
    (by norm_num)).mul_left ((2045 / 2048) ^ K)
  refine (hasSum_le (fun n => ?_) hs.hasSum hq).trans ?_
  · rw [← pow_add]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (he n)
  · have hc : (2 * 2048 * 2045 ^ K * 2 ^ 128 : ℝ) ≤ 3 * 2048 ^ K := by exact_mod_cast hK
    rw [div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    norm_num at hc ⊢; linarith

theorem sum_weight_le (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (2045 / 2048 : ℝ) ^ (f i * f i) ≤
      (((List.range n).map fun j => weightUp (f j)).sum : ℕ) / 2 ^ 200 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, Nat.cast_add,
      add_div]
    exact add_le_add ih (by simpa using weight_le (f n))

theorem total_aux {a K T : ℕ} (he : K = (a + 1) * (a + 1))
    (hK : TailOk K) (hc : TotalOk a T) :
    ∑' n : ℤ, exp (-π * ((n - (0 : ℝ)) ^ 2 / s0 ^ 2)) ≤ T / 2 ^ 200 := by
  unfold TotalOk at hc
  have hs := summable_exp_shift s0_pos 0
  simp only [sub_zero, exp_s0_int] at hs ⊢
  obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, g = fun n => (2045 / 2048) ^ (n * n) := ⟨_, rfl⟩
  have h1 : Summable g := by
    simpa [hg, Function.comp_def] using hs.comp_injective (Nat.cast_injective (R := ℤ))
  have h2 : Summable fun n => g (n + 1) := (summable_nat_add_iff 1).2 h1
  have e : ∀ n : ℕ, (-((n : ℤ) + 1)).natAbs = n + 1 := fun n => by omega
  have split : ∑' n : ℤ, (2045 / 2048 : ℝ) ^ (n.natAbs * n.natAbs) = ∑' n, g n + ∑' n, g (n + 1) := by
    have := tsum_of_nat_of_neg_add_one
      (f := fun n : ℤ => (2045 / 2048 : ℝ) ^ (n.natAbs * n.natAbs))
      (by simpa only [hg, Int.natAbs_natCast] using h1) (by simpa only [e, hg] using h2)
    simpa only [e, Int.natAbs_natCast, hg] using this
  have tail : ∑' n, g (n + (a + 1)) ≤ 1 / 2 ^ 129 := by
    have h3 := (summable_nat_add_iff (a + 1)).2 h1
    simp only [hg] at h3 ⊢
    exact tail_le h3 (fun n => by nlinarith) hK
  have b1 : ∑ i ∈ Finset.range (a + 1), g i ≤
      (((List.range (a + 1)).map weightUp).sum : ℕ) / 2 ^ 200 := by
    simpa only [hg] using sum_weight_le (fun j => j) (a + 1)
  have b2 : ∑ i ∈ Finset.range a, g (i + 1) ≤
      (((List.range a).map fun j => weightUp (j + 1)).sum : ℕ) / 2 ^ 200 := by
    simpa only [hg] using sum_weight_le (· + 1) a
  rw [split, ← h1.sum_add_tsum_nat_add (a + 1), ← h2.sum_add_tsum_nat_add a]
  simp only [add_assoc]
  generalize ((List.range (a + 1)).map weightUp).sum = A at b1 hc
  generalize ((List.range a).map fun j => weightUp (j + 1)).sum = B at b2 hc
  have : ((A : ℝ) + B + 2 ^ 72) / 2 ^ 200 ≤ T / 2 ^ 200 := by gcongr; exact_mod_cast hc
  have e2 : ((A : ℝ) + B + 2 ^ 72) / 2 ^ 200 = A / 2 ^ 200 + B / 2 ^ 200 + 2 * (1 / 2 ^ 129) := by
    field_simp
  linarith

theorem total_le : ∑' n : ℤ, exp (-π * ((n - (0 : ℝ)) ^ 2 / s0 ^ 2)) ≤ totalUp / 2 ^ 200 :=
  total_aux (a := 255) (K := 65536) (by norm_num) tail_check total_check

/-- No value is more than 1 + 2^-130 times as likely under the base sampler as under D(ℤ, s0). -/
theorem base1_dom : Dom (1 + 1 / 2 ^ 130) 0 base1 (dGauss s0 0) := by
  refine Dom.of_apply fun v => (base1_le v).trans ?_
  rcases lt_or_ge 255 v.natAbs with hj | hj
  · rw [massUp_eq_zero hj]; simp
  have hc := (Nat.cast_le (α := ℝ)).2 (mass_check v.natAbs (List.mem_range.2 (by omega)))
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at hc
  have hZ := total_le
  have hZ0 : 0 < ∑' n : ℤ, exp (-π * ((n - (0 : ℝ)) ^ 2 / s0 ^ 2)) :=
    (summable_exp_shift s0_pos 0).tsum_pos (fun _ => (exp_pos _).le) 0 (exp_pos _)
  rw [dGauss_apply s0_pos, tsum_rho_eq s0_pos, sub_zero, rho_s0, ← ENNReal.ofReal_inv_of_pos hZ0,
    ← ENNReal.ofReal_mul (by positivity)]
  generalize ∑' n : ℤ, exp (-π * ((n - (0 : ℝ)) ^ 2 / s0 ^ 2)) = Z at hZ hZ0
  generalize totalUp = T at hZ hc
  generalize massUp v.natAbs = m at hc
  generalize v.natAbs * v.natAbs = k at hc
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_ofReal (by positivity)]
  simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat,
    ENNReal.toReal_one]
  have hA : (0 : ℝ) < 2048 ^ k := by positivity
  rw [div_pow, ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ hZ0]
  calc (m : ℝ) / 2 ^ 159 * Z ≤ m / 2 ^ 159 * (T / 2 ^ 200) := by gcongr
    _ = (m : ℝ) * T * 2 ^ 130 * 2048 ^ k / (2 ^ 130 * (2 ^ 159 * 2 ^ 200) * 2048 ^ k) := by field_simp
    _ ≤ (2 ^ 130 + 1 : ℝ) * 2 ^ 359 * 2045 ^ k / (2 ^ 130 * (2 ^ 159 * 2 ^ 200) * 2048 ^ k) := by gcongr
    _ = _ := by rw [← pow_add]; field_simp

end Sylvanite.Sample
