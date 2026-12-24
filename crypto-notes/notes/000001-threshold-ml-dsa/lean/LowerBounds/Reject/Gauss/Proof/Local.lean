import LowerBounds.Reject.Gauss.Proof.Numbers
/-! # Local tests under honest play

For a local test the chance of a pass is a product over the parties, so the bounds for one party multiply with no help
from corrupt parties. -/
noncomputable section
namespace LowerBounds.Reject.Gauss
open MeasureTheory ProbabilityTheory Real Function Common Finset
open scoped ENNReal NNReal

/-- A product exceeds another by at most the sum of what each factor adds. -/
theorem prod_le_prod_add {ι : Type*} [DecidableEq ι] (s : Finset ι) (m ρ : ι → ℝ≥0∞) :
    ∏ i ∈ s, m i ≤ ∏ i ∈ s, ρ i + ∑ j ∈ s, (m j - ρ j) * ∏ i ∈ s.erase j, m i := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have e : ∑ j ∈ s, (m j - ρ j) * ∏ i ∈ (insert a s).erase j, m i =
        m a * ∑ j ∈ s, (m j - ρ j) * ∏ i ∈ s.erase j, m i := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [erase_insert_of_ne (fun h => ha (by rw [h]; exact hj)), prod_insert (fun h => ha (mem_of_mem_erase h))]; ring
    rw [prod_insert ha, prod_insert ha, sum_insert ha, erase_insert ha, e]
    rcases le_total (m a) (ρ a) with h | h
    · refine (mul_le_mul_right ih _).trans ?_
      rw [mul_add]
      exact add_le_add (mul_le_mul_left h _) le_add_self
    · calc m a * ∏ i ∈ s, m i = ρ a * ∏ i ∈ s, m i + (m a - ρ a) * ∏ i ∈ s, m i := by
            rw [← add_mul, add_tsub_cancel_of_le h]
        _ ≤ ρ a * (∏ i ∈ s, ρ i + ∑ j ∈ s, (m j - ρ j) * ∏ i ∈ s.erase j, m i) + (m a - ρ a) * ∏ i ∈ s, m i := by
            gcongr
        _ ≤ _ := by
            rw [mul_add, add_assoc, add_comm (ρ a * ∑ j ∈ s, _)]
            gcongr

variable {T R n : ℕ} {D : Type} {M : Model T R n D}

theorem localTests_holds : LocalTests := by
  intro T R n D M τ ε b₀ K κ w ⟨l, hl, ha⟩ h hτ hc hw hW hε hk hK hx hTx hκ0 hκ2 hκb
  set x := gain ε K with hxd
  have hx0 : 0 < x := mul_pos (sqrt_pos.2 hε) (by positivity)
  have hx1 : 0 < 1 - x := sub_pos.2 hx
  have hT1 : 0 < 1 - T * x := sub_pos.2 hTx
  have ht : M.TestOk := fun d => by
    rw [show M.acc d = fun x => ∏ j, l j d (x j) from funext (ha d)]
    exact ⟨Finset.measurable_prod _ fun j _ => (hl j d).1.comp (measurable_pi_apply j), fun x =>
      ⟨prod_nonneg fun j _ => ((hl j d).2 _).1, prod_le_one₀ (fun j _ => ((hl j d).2 _).1) fun j _ => ((hl j d).2 _).2⟩⟩
  have h1 : M.passHonest ≤ 1 := Model.pass_le_one ht M.allowed_honest
  rcases hκ0.eq_or_lt with rfl | hκ
  · refine h1.trans (ENNReal.one_le_ofReal.2 ?_)
    rw [one_le_div hT1, neg_zero, exp_zero]
    exact (sub_le_self _ (by positivity)).trans (one_le_pow₀ ((one_le_div hx1).2 (by linarith)))
  have hb : b₀ ≠ 0 := by rintro rfl; simp at hκb; linarith
  have hL := level_pos hK
  have hη : 0 < x / (1 - x) := by positivity
  have hkept : ∀ j, 0 ≤ M.kept j τ K κ w := fun j => by
    have := M.inverse_nonneg j hτ hw
    unfold Model.kept; positivity
  choose G hG herr using hk
  set lam := (1 + 1 / (x / (1 - x))) * (1 + √(rarity K)) ^ 2 with hlam
  have hl' : lam * ε = x := by
    have : (1 + √(rarity K)) ^ 2 * ε = x ^ 2 := by rw [hxd, gain, mul_pow, sq_sqrt hε.le]; ring
    rw [hlam, mul_assoc, this]; field_simp; ring
  let m : D → Fin T → ℝ≥0∞ := fun d j => ∫⁻ s, ENNReal.ofReal (l j d s) ∂M.stateDist j
  let ρ : Fin T → ℝ≥0∞ := fun j => ENNReal.ofReal ((1 + x / (1 - x)) * M.kept j τ K κ w)
  let err : Fin T → D → ℝ≥0∞ := fun j d => ∫⁻ x, ∫⁻ u, ∫⁻ z,
    ENNReal.ofReal (hell (M.passDensity j d x u z) (G j d (x, z))) ∂volume ∂M.keyDist j ∂M.playDist (fun _ => honest) d
  have hp : ∀ d, ∫⁻ x, ENNReal.ofReal (M.acc d x) ∂M.playDist (fun _ => honest) d = ∏ j, m d j := fun d => by
    simp_rw [Model.playDist_honest, ha d, ENNReal.ofReal_prod_of_nonneg fun j _ => ((hl j d).2 _).1]
    exact lintegral_pi_prod M.stateDist fun j => (hl j d).1.ennreal_ofReal
  have hbest : ∀ j d, M.best (fun _ => honest) j d ≤ ∏ i ∈ univ.erase j, m d i := fun j d => by
    refine essSup_le_of_ae_le _ (ae_of_all _ fun s => ?_)
    have e := lintegral_pi_prod M.stateDist (f := fun i a => if i = j then 1 else ENNReal.ofReal (l i d a))
      fun i => by split_ifs; exacts [measurable_const, (hl i d).1.ennreal_ofReal]
    calc M.given (fun _ => honest) j d s
        ≤ ∫⁻ x, ∏ i, (if i = j then 1 else ENNReal.ofReal (l i d (x i))) ∂Measure.pi M.stateDist := by
          rw [Model.given, Model.playDist_honest]
          refine lintegral_mono fun x => ?_
          rw [ha, ENNReal.ofReal_prod_of_nonneg fun i _ => ((hl i d).2 _).1]
          refine prod_le_prod' fun i _ => ?_
          split_ifs with hi
          · exact ENNReal.ofReal_le_one.2 ((hl i d).2 _).2
          · rw [update_of_ne hi]
      _ = _ := by
          rw [e, ← mul_prod_erase _ _ (mem_univ j)]
          simp only [if_true, lintegral_const, measure_univ, one_mul]
          exact prod_congr rfl fun i hi => by simp only [if_neg (ne_of_mem_erase hi), m]
  have hd : ∀ d, ∏ j, m d j ≤ ∏ j, ρ j + ∑ j, ENNReal.ofReal lam * err j d := fun d => by
    refine (prod_le_prod_add univ (m d) ρ).trans (add_le_add_right (sum_le_sum fun j _ => ?_) _)
    have s1 := Model.step_at j d ht h hτ hc hw (Model.spread_ne hb hW j) hK hκ hκ2 hη M.allowed_honest rfl (hG j d)
    rw [hp d, ← mul_prod_erase _ _ (mem_univ j)] at s1
    have fin : ∏ i ∈ univ.erase j, m d i ≠ ∞ := ENNReal.prod_ne_top fun i _ => ne_top_of_le_ne_top ENNReal.one_ne_top
      ((lintegral_mono fun s => ENNReal.ofReal_le_one.2 ((hl i d).2 s).2).trans (by simp))
    rw [ENNReal.sub_mul fun _ _ => fin]
    exact tsub_le_iff_left.2 (s1.trans (add_le_add_left (mul_le_mul_right (hbest j d) _) _))
  have main : M.passHonest ≤ ∏ j, ρ j + ENNReal.ofReal (T * x) * M.passHonest := by
    calc M.passHonest = ∑' d, M.data d * ∏ j, m d j := by simp only [Model.passHonest, Model.pass, mean, hp]
      _ ≤ ∑' d, M.data d * (∏ j, ρ j + ∑ j, ENNReal.ofReal lam * err j d) :=
          ENNReal.tsum_le_tsum fun d => mul_le_mul_right (hd d) _
      _ = ∏ j, ρ j + ∑ j, ENNReal.ofReal lam * M.simError j (fun _ => honest) (G j) := by
          simp_rw [mul_add, mul_sum]
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, M.data.tsum_coe, one_mul,
            Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
          simp_rw [mul_left_comm (M.data _), ENNReal.tsum_mul_left]; rfl
      _ ≤ ∏ j, ρ j + ∑ _j : Fin T, ENNReal.ofReal lam * (ENNReal.ofReal ε * M.passHonest) := by
          gcongr with j; exact herr j
      _ = _ := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← mul_assoc, mul_assoc (T : ℝ≥0∞),
            ← ENNReal.ofReal_mul (by positivity), hl', ENNReal.ofReal_mul (Nat.cast_nonneg T), ENNReal.ofReal_natCast]
  have hρ : ∏ j, ρ j ≤ ENNReal.ofReal ((exp (-κ) / (1 - x)) ^ T) := by
    rw [← ENNReal.ofReal_prod_of_nonneg fun j _ => mul_nonneg (by positivity) (hkept j)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, show 1 + x / (1 - x) = 1 / (1 - x) by field_simp; ring,
      div_eq_mul_one_div (exp _), mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (Model.prod_kept_le h hτ hw hW hK hκ hκb) (by positivity)
  have fin : M.passHonest ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top h1
  have h2 := main.trans (add_le_add_left hρ _)
  have hp0 := M.passHonest.toReal_nonneg
  rw [← ENNReal.ofReal_toReal fin, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  rw [← ENNReal.ofReal_toReal fin]
  refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ hT1).2 ?_)
  linarith

theorem local65_le {T : ℕ} {D : Type} {M : Model T 11 256 D} (h : Mldsa65 M) (hl : M.Local)
    (hk : M.KeyFreeChecked (1 / 2 ^ 64)) {s κ N : ℝ} (hs2 : s ^ 2 ≤ 0.96465 * T) (hκ0 : 0 ≤ κ) (hκ2 : κ ≤ 2)
    (hκ : κ ≤ level 8 * s * 0.020277) (hN : 0 < N) (hT : T * (0.009338 : ℝ) < 1)
    (hc : N ≤ ((∑ i ∈ range 9, κ ^ i / i.factorial) * (1 - 0.009338)) ^ T * (1 - T * 0.009338)) :
    M.passHonest ≤ ENNReal.ofReal (1 / N) := by
  have hx := gain_eight
  have hL := level_pos (K := 8) (by norm_num)
  have hs' : s ≤ √(discount (256 : ℕ) 49 weight65 * T) :=
    le_sqrt_of_sq_le (hs2.trans (by gcongr; exact discount65))
  have hT' : T * gain (1 / 2 ^ 64) 8 ≤ T * 0.009338 := by gcongr
  have main := localTests_holds T 11 256 D M 49 (1 / 2 ^ 64) 0.020277 8 κ weight65 hl h.2.1 (by norm_num)
    (challengesOk65 h) weights65 (wide65 h) (by norm_num) hk (by norm_num) (by linarith) (by linarith) hκ0 hκ2
    (hκ.trans (by gcongr))
  refine main.trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 : 0 < 1 - gain (1 / 2 ^ 64) 8 := by linarith
  rw [exp_neg, ← one_div, div_div, div_pow, one_pow, div_div]
  refine one_div_le_one_div_of_le hN (hc.trans ?_)
  have h2 : 0 ≤ 1 - T * (0.009338 : ℝ) := by linarith
  gcongr
  exact Real.sum_le_exp_of_nonneg hκ0 9

theorem attemptsLocal_holds : AttemptsLocal := by
  have e : ∀ N : ℕ, 0 < N → ENNReal.ofReal (1 / (N : ℝ)) = 1 / (N : ℝ≥0∞) := fun N hN => by
    rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hN), ENNReal.ofReal_one, ENNReal.ofReal_natCast]
  refine fun D => ⟨fun M h hl hk => ?_, fun M h hl hk => ?_, fun M h hl hk => ?_⟩
  · refine (local65_le h hl hk (s := 2.94649) (κ := 0.4852) (N := (66 : ℕ)) (by norm_num) (by norm_num) (by norm_num)
      (by unfold level; norm_num) (by norm_num) (by norm_num) ?_).trans (e 66 (by norm_num)).le
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]; norm_num
  · refine (local65_le h hl hk (s := 3.5412) (κ := 0.5831) (N := (1500 : ℕ)) (by norm_num) (by norm_num) (by norm_num)
      (by unfold level; norm_num) (by norm_num) (by norm_num) ?_).trans (e 1500 (by norm_num)).le
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]; norm_num
  · refine (local65_le h hl hk (s := 4.04957) (κ := 0.66685) (N := (60000 : ℕ)) (by norm_num) (by norm_num)
      (by norm_num) (by unfold level; norm_num) (by norm_num) (by norm_num) ?_).trans (e 60000 (by norm_num)).le
    simp only [sum_range_succ, sum_range_zero, Nat.factorial]; norm_num

end LowerBounds.Reject.Gauss
