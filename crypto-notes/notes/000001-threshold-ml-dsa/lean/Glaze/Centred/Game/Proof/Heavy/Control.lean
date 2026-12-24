import Common.Tools.Product
import Glaze.Centred.Game.Proof.Heavy.Plan
import Glaze.Centred.Game.Proof.Figures.Sphere
import Glaze.Centred.Game.Proof.Figures.Derived
import Glaze.Centred.Game.Proof.Figures.HonestWrap
-- A copy of `Glaze.Game.Proof.Heavy.Control` for lists of rows, files and three widths.
/-! # A plain draw does not cover the weights -/
noncomputable section
namespace Glaze.Game.Heavy
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest Pingo.Scores
open Finset hiding image
open scoped ENNReal RealInnerProductSpace
open Qty Qty.Honest
set_option exponentiation.threshold 600

theorem cap_ge : .ofReal (3.1 / 10 ^ 4) ≤ projLaw 256 1 (Set.Iio (-0.1831)) := by
  have := projLaw_prob 256 1
  have s : projLaw 256 1 (Set.Iio (-0.1831)) = projLaw 256 1 (Set.Ioi 0.1831) := by
    conv_lhs => rw [← projLaw_neg 256 1]
    rw [Measure.map_apply measurable_neg measurableSet_Iio]; congr 1; ext x; simp
  have d : 6.3 ≤ dens := by
    have : 63 * (2 ^ 128 * Nat.factorial 127) ≤ 10 * Nat.doubleFactorial 255 := by decide +kernel
    have : (63 : ℝ) * (2 ^ 128 * (Nat.factorial 127 : ℕ)) ≤ 10 * (Nat.doubleFactorial 255 : ℕ) := by exact_mod_cast this
    unfold Qty.dens
    rw [le_div_iff₀ (by positivity)]
    generalize (2 ^ 128 * (Nat.factorial 127 : ℕ) : ℝ) = a at *
    linarith
  have i := setIntegral_projLaw (fun _ => 1) (measurableSet_Ioi (a := (0.1831 : ℝ)))
  have e : Set.Ioi (0.1831 : ℝ) ∩ Set.Icc (-1) 1 = Set.Ioc 0.1831 1 := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, by linarith [h.1], h.2⟩⟩
  rw [setIntegral_const, smul_eq_mul, mul_one, e, ← intervalIntegral.integral_of_le (by norm_num)] at i
  rw [s, ← ofReal_measureReal (measure_ne_top _ _), i]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (intervalIntegral.integral_mono_on (f := fun t => 6.3 * (t * (1 - t ^ 2) ^ 127)) (by norm_num)
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_))
  · rw [intervalIntegral.integral_const_mul, integral_cap]; norm_num
  · have p : 0 ≤ (1 - t ^ 2) ^ 127 := pow_nonneg (by nlinarith [ht.1, ht.2]) _
    rw [mul_one]
    exact mul_le_mul d (mul_le_of_le_one_left p ht.2) (mul_nonneg (by linarith [ht.1]) p) dens_pos.le

variable {R : Rotation} {ρ : Row}
/-- Two entries of the last row of the matrix point against the pad. -/
def Against (w : Twist R) : Prop := -(5 * (2 ^ 40 + 2 ^ 24)) ≤ 3 * R.computed w.word 256 0 + 4 * R.computed w.word 256 1 ∧
  3 * R.computed w.word 256 0 + 4 * R.computed w.word 256 1 ≤ -1006053139415
theorem against_ge (hR : R.NearHaar) : .ofReal (3 / 10 ^ 4) ≤ mean R.twist fun w => ind (Against w) := by
  have := projLaw_prob 256 1
  let a : Vec 257 := WithLp.toLp 2 fun t => if t = 0 then 0.6 else if t = 1 then 0.8 else 0
  let k : Vec 257 := EuclideanSpace.single 256 1
  have two (f : Fin 257 → ℝ) : ∑ t, f t * a t = f 0 * 0.6 + f 1 * 0.8 := by
    rw [← sum_subset (subset_univ {0, 1}) fun t _ h => by
      simp only [mem_insert, mem_singleton, not_or] at h
      simp [a, h.1, h.2], sum_pair (by decide)]
    simp [a]
  have na : ‖a‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq]
    simp only [sq, two]
    simp [a]; norm_num
  have nk : ‖k‖ = 1 := by simp [k]
  have ip (ω) : ⟪k, R.mean ω a⟫ = (3 * R.computed ω 256 0 + 4 * R.computed ω 256 1 : ℤ) / (5 * 2 ^ 40) := by
    rw [EuclideanSpace.inner_single_left]
    simp only [Rotation.mean, two, map_one, one_mul]
    push_cast; ring
  have bad : mean R.law (fun ω => ind (-0.183 ≤ ⟪k, R.mean ω a⟫)) ≤ .ofReal (1 - 3 / 10 ^ 4) := by
    refine (mean_ind ..).trans_le ((hR.tails k a nk na _).trans ?_)
    have p : projLaw 256 1 (Set.Ici (-0.183 - 2.1 / 10 ^ 5)) ≤ .ofReal (1 - 3.1 / 10 ^ 4) := by
      rw [ENNReal.ofReal_sub _ (by norm_num), ENNReal.ofReal_one, ← Set.compl_Iio, prob_compl_eq_one_sub measurableSet_Iio]
      exact tsub_le_tsub_left (cap_ge.trans (measure_mono (Set.Iio_subset_Iio (by norm_num)))) _
    have q {x : ℝ} (h : x ≤ -21) : (2 : ℝ≥0∞) ^ x ≤ .ofReal (1 / 2 ^ 21) := by
      refine (ENNReal.rpow_le_rpow_of_exponent_le one_le_two h).trans_eq ?_
      rw [ENNReal.rpow_neg, one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat,
        ENNReal.rpow_ofNat]
    refine (add_le_add (mul_le_mul' (add_le_add_right (q (by norm_num)) _) p) (q (by norm_num))).trans ?_
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have good : .ofReal (3 / 10 ^ 4) ≤ mean R.law fun ω => ind ¬ (-0.183 ≤ ⟪k, R.mean ω a⟫) := by
    rw [← ENNReal.add_le_add_iff_left (a := .ofReal (1 - 3 / 10 ^ 4)) ENNReal.ofReal_ne_top, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      sub_add_cancel, ENNReal.ofReal_one]
    exact (mean_ind_add_not _ _).ge.trans (add_le_add_left bad _)
  simp only [Rotation.twist, mean_bind', mean_pure', Against, mean_const]
  refine good.trans (mean_mono _ fun ω h => ind_mono fun c => ?_)
  have n := (abs_real_inner_le_norm k (R.mean ω a)).trans (mul_le_mul_of_nonneg_left (hR.norm ω h a) (norm_nonneg k))
  rw [ip, nk, na, abs_le, le_div_iff₀ (by norm_num)] at n
  rw [ip, not_le, div_lt_iff₀ (by norm_num)] at c
  generalize 3 * R.computed ω 256 0 + 4 * R.computed ω 256 1 = X at *
  constructor
  · exact_mod_cast (by linarith [n.1] : (-(5 * (2 ^ 40 + 2 ^ 24)) : ℝ) ≤ X)
  · exact_mod_cast (by linarith : (X : ℝ) ≤ -1006053139415)

/-- An entry with no key part and a direction on two places. -/
def flatEntry : Entry := ⟨0, fun t => if t = 0 then 2460 else if t = 1 then 3280 else 0, 0, 0⟩
theorem flat_sum (f : Fin 257 → ℤ) : ∑ t, f t * flatEntry.a t = f 0 * 2460 + f 1 * 3280 := by
  rw [← sum_subset (subset_univ {0, 1}) fun t _ h => by
    simp only [mem_insert, mem_singleton, not_or] at h
    simp [flatEntry, h.1, h.2], sum_pair (by decide)]
  simp [flatEntry]
theorem flat_facts (b : ρ.b = 63892) (c : Chal) {w : Twist R} (h : Against w) :
    flatEntry.InRange ρ w c ∧ flatEntry.top ρ w c ≤ -1477100 := by
  have z : polyMul (selfAdjoint flatEntry.κ) c = 0 := funext fun k => by simp [polyMul, selfAdjoint, flatEntry]
  have r : flatEntry.room ρ c = 63892 * 63892 := by simp [Entry.room, z, b]
  have t : flatEntry.top ρ w c = (63892 * (w.rounded 256 0 * 2460 + w.rounded 256 1 * 3280) + 265720) / 9 ^ 6 := by
    simp only [Entry.top, flat_sum]
    rw [Fin.sum_univ_castSucc (n := 256)]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, z, r, Int.sqrt_eq, Pi.zero_apply, zero_mul, sum_const_zero, zero_add]
    rfl
  have c0 := (w.coins 256 0).2
  have c1 := (w.coins 256 1).2
  obtain ⟨h1, h2⟩ := h
  have both : -21523360 ≤ flatEntry.top ρ w c ∧ flatEntry.top ρ w c ≤ -1477100 := by
    rw [t, Twist.rounded, Twist.rounded]
    omega
  refine ⟨⟨fun t => ?_, fun t => ?_, ?_, by rw [r]; norm_num, abs_le.2 ⟨both.1, by omega⟩⟩, both.2⟩
  · simp only [flatEntry]; split_ifs <;> norm_num
  · simp only [flatEntry, Pi.zero_apply, abs_zero]; split_ifs <;> norm_num
  · simp only [sq, flat_sum]; simp [flatEntry]

theorem lack_ge (B : ρ.B ≤ 0.125) (B0 : 0 ≤ ρ.B) {hi : ℤ} (h : ρ.start - hi ≤ -182250000000) (lo : ℤ) :
    .ofReal 0.5 * 128⁻¹ ≤ ∑' v, lack ρ 2 hi lo v := by
  have := chiLaw_prob (n := 257) (by norm_num)
  have m (g : ℤ → ℝ≥0∞) : ∑' n, uncut ρ 2 n * g n = mean (freeSum ρ (chiLaw 257) 2) fun x => g x.1 := (mean_map _ Prod.fst g)
  have low : mean (freeSum ρ (chiLaw 257) 2) (fun x => ind ¬ (-180000000000 ≤ x.1)) ≤ .ofReal 0.5 := by
    have u := unit_near
    refine (mean_mono _ (g' := fun x => .ofReal (exp (-2.4)) * weigh (-8) x.1) fun x _ => ?_).trans ?_
    · by_cases c : -180000000000 ≤ x.1
      · rw [ind_neg (not_not.2 c)]; exact zero_le
      · have : (x.1 : ℝ) ≤ -180000000000 := by exact_mod_cast (not_le.1 c).le
        rw [ind_pos c, weigh, ← ENNReal.ofReal_mul (exp_pos _).le, ← exp_add]
        exact ENNReal.one_le_ofReal.2 (one_le_exp (by nlinarith [u.1]))
    · rw [mean_mul, mgf_freeSum]
      refine (mul_le_mul_right (pow_le_pow_left' ((mgf_chi ..).trans (factor_exp (by norm_num) _)) 2) _).trans ?_
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (exp_pos _).le, mul_pow, mul_left_comm, ← exp_nat_mul, ← exp_add]
      refine ENNReal.ofReal_le_ofReal ?_
      have s : Prem.s2 ≤ 1 / 10 ^ 6 := by unfold Prem.s2; nlinarith [u.1, u.2]
      have e : exp (-2.4 + (2 : ℕ) * ((ρ.B ^ 2 + Prem.s2) * ((-8) ^ 2 - -8) / 2)) ≤ exp (-1) :=
        exp_le_exp.2 (by push_cast; nlinarith)
      have f : exp (-1 : ℝ) ≤ 0.4 := by simpa using Prem.exp_neg_nat_le 1
      exact (mul_le_mul_of_nonneg_left (e.trans f) (by positivity)).trans (by norm_num)
  have high : .ofReal 0.5 ≤ mean (freeSum ρ (chiLaw 257) 2) fun x => ind (-180000000000 ≤ x.1) := by
    rw [← ENNReal.add_le_add_iff_right (a := .ofReal 0.5) ENNReal.ofReal_ne_top, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      show (0.5 + 0.5 : ℝ) = 1 by norm_num, ENNReal.ofReal_one]
    exact (mean_ind_add_not _ _).ge.trans (add_le_add_right low _)
  refine (mul_le_mul_left (high.trans (m fun n => ind (-180000000000 ≤ n)).ge) _).trans ?_
  rw [← ENNReal.tsum_mul_right]
  refine le_trans ?_ (ENNReal.tsum_le_tsum (f := fun v => terms (Set.Iio 0) (uncut ρ 2) v * ind (ρ.start - hi ≤ v)) fun v => ?_)
  · rw [tsum_terms']
    refine ENNReal.tsum_le_tsum fun n => (mul_assoc ..).trans_le (mul_le_mul_right (le_trans ?_ (ENNReal.le_tsum ⟨-1, by norm_num⟩)) _)
    refine le_trans ?_ (single_le_sum (fun _ _ => zero_le) (mem_univ (127 : Fin 128)))
    have : (combIntegers.getD (127 : Fin 128) 0 : ℤ) = 410067074096 := by decide +kernel
    rw [mul_comm]
    exact mul_le_mul' (by simp) (ind_mono fun c => by simp only [this]; omega)
  · rw [Prem.mul_ind, lack]
    split_ifs <;> simp [add_assoc]

theorem plain_fails (hR : R.NearHaar) (hρ : ρ ∈ rows) (T : ρ.T' = 18) (F : ρ.fewest = 2) (M : ρ.m = 9) (N : ρ.N = 25) (bt : ρ.bt = 1250)
    (d : (ρ.m₀, ρ.b, ρ.half, ρ.start) = (9, 63892, 4647206067, 2977211686434)) :
    ¬ CoversUpTo (1 + 0.274 / 2 ^ 72) (2⁻¹ ^ 200) fun _ _ _ h => plain ρ R h := fun h => by
  obtain ⟨c, fit⟩ := Prem.exists_fit
  simp only [Prod.mk.injEq] at d
  obtain ⟨m₀, b, half, start⟩ := d
  obtain ⟨C, -, hC⟩ := exists_subset_card_eq (s := (univ : Finset (Party ρ))) (n := 16) (by rw [card_univ, Fintype.card_fin, N]; norm_num)
  obtain ⟨spill, cover, sum⟩ := h.2 C 2 (fun _ => some flatEntry) c F.le (by omega) (by omega) fit
  set p := mean (tossed ρ R) fun ω => ind (∀ l ∈ C, Against (ω l)) with hp
  have p0 : .ofReal ((3 / 10 ^ 4) ^ 16) ≤ p := by
    have e (ω : Party ρ → Twist R) : ind (∀ l ∈ C, Against (ω l)) = ∏ l, ind (l ∈ C → Against (ω l)) := by
      by_cases a : ∀ l ∈ C, Against (ω l)
      · rw [ind_pos a, prod_eq_one fun l _ => ind_pos (a l)]
      · obtain ⟨l, hl⟩ := not_forall.1 a
        rw [ind_neg a, prod_eq_zero (mem_univ l) (ind_neg hl)]
    simp only [hp, mean, e, tossed, indep_apply, ← prod_mul_distrib]
    rw [Subgaussian.tsum_pi (B := fun _ => Twist R) fun l w => R.twist w * ind (l ∈ C → Against w), ENNReal.ofReal_pow (by norm_num), ← hC,
      ← prod_const, ← Fintype.prod_ite_mem]
    refine prod_le_prod' fun l _ => ?_
    split_ifs with m
    · simp only [m, forall_const]; exact against_ge hR
    · simp only [m, false_imp_iff, ind_true, mul_one, PMF.tsum_coe, le_refl]
  have left : .ofReal 0.5 * 128⁻¹ * p ≤ ∑' x, weight C (fun _ => some flatEntry) c 2 x * ind (∀ l ∈ C, Against (R := R) (x.1 l)) := by
    rw [hp, ← mean_mul, mean, ENNReal.tsum_prod']
    refine ENNReal.tsum_le_tsum fun ω => ?_
    simp only [weight, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, mul_assoc (tossed ρ R ω)]
    refine mul_le_mul_right ?_ _
    by_cases a : ∀ l ∈ C, Against (ω l)
    swap; · simp only [ind_neg a, mul_zero, le_refl]
    have pr : Provable C (fun _ => some flatEntry) ω c := fun l m => ⟨_, rfl, (flat_facts b c (a l m)).1⟩
    simp only [if_pos pr]
    refine mul_le_mul_left (lack_ge ((B_near hρ).2.trans (by rw [bt]; norm_num)) (le_trans (by norm_num) (B_range hρ).1) ?_ _) _
    have : #C • (197700000000 : ℤ) ≤ most C (fun _ => some flatEntry) ω c := card_nsmul_le_sum _ _ _ fun l m => by
      have s := Qty.shell_lt (flatEntry.j + (ω l).shift) (flatEntry.j' + (ω l).shift')
      have r : (15066 : ℤ) ≤ highEnd (flatEntry.shell (ω l)) := by
        rw [Entry.shell, (tables _ s).2]
        exact_mod_cast (by decide +kernel : ∀ s < 63, 15066 ≤ highTable.getD s 0) _ s
      have t := (flat_facts b c (a l m)).2
      refine le_trans ?_ (add_le_add_left (le_max_right ..) _)
      simp only [scoreAt, Option.elim, m₀, half, slack, Nat.cast_ofNat]
      nlinarith [mul_nonneg (sub_nonneg.2 r) (sub_nonneg.2 t)]
    rw [hC] at this
    simp only [nsmul_eq_mul] at this
    omega
  have right : ∑' x, plain ρ R 2 x * ind (∀ l ∈ C, Against (R := R) (x.1 l)) = p := by
    show mean (plain ρ R 2) _ = _
    simp only [plain, mean_bind', mean_pure', mean_const, hp]
  have all : .ofReal 0.5 * 128⁻¹ * p ≤ .ofReal 0.001 * p + .ofReal (2⁻¹ ^ 200) := by
    refine left.trans ((ENNReal.tsum_le_tsum fun x => (mul_le_mul_left (cover x) _).trans ((add_mul ..).trans_le
      (add_le_add (mul_assoc ..).le (mul_le_of_le_one_right' (ind_le_one _))))).trans ?_)
    rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, right]
    exact add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal (by norm_num)) _) sum
  rw [← ENNReal.ofReal_ofNat 128, ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    show (0.5 * 128⁻¹ : ℝ) = 0.001 + 0.00290625 by norm_num, ENNReal.ofReal_add (by norm_num) (by norm_num), add_mul,
    ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (mean_ind_ne_top _ _))] at all
  have := (mul_le_mul_right p0 _).trans all
  rw [← ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
  norm_num at this

end Glaze.Game.Heavy
