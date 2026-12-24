import LowerBounds.Reject.Gauss.Witness.Cut
import LowerBounds.Reject.Gauss.Proof.Challenge
/-! # The hypotheses can be met, and two of them cannot be dropped

At ML-DSA-65's numbers, with equal pieces and key parts at the hard pair `(1.41, 6.3)`, and for any distribution of
challenges:

* `witness`: the local cut meets every hypothesis of `AttemptsMldsa65` and passes once in 250, 15,200 and 1,950,000
  attempts at 9, 13 and 17 parties, where the lower bound is 66, 1,500 and 60,000;
* `control_checked`: with checked inputs in place of free ones, the joint cut passes once in 5, 11 and 22 attempts, so
  the bound fails;
* `control_narrow`: with key parts of width 0 the test that always passes is key-free with no error. -/
noncomputable section
namespace LowerBounds.Reject.Gauss
open MeasureTheory ProbabilityTheory Real Finset Function
open scoped ENNReal NNReal

variable {D : Type}

/-- `T` parties with equal pieces and key parts of deviations `ρ₁` and `ρ₂` on the two blocks. -/
def equal65 (T : ℕ) (data : PMF D) (c : D → Fin 256 → ℤ) (ρ₁ ρ₂ : ℝ) (acc : D → (Fin T → State 11 256) → ℝ) :
    Model T 11 256 D where
  data := data
  chal d := negacyclic (c d)
  width := width65
  share _ _ := 1 / T
  spread _ r := if r.val < 5 then ρ₁ else ρ₂
  acc := acc

/-- The local cut at level `g`. -/
def local65 (T : ℕ) (data : PMF D) (c : D → Fin 256 → ℤ) (g : ℝ) : Model T 11 256 D :=
  equal65 T data c 6.3 1.41 fun d x => ∏ j, min 1 (g * (equal65 T data c 6.3 1.41 fun _ _ => 0).ratio j d (x j))

/-- The joint cut at level `g`. -/
def joint65 (T : ℕ) (data : PMF D) (c : D → Fin 256 → ℤ) (g : ℝ) : Model T 11 256 D :=
  equal65 T data c 6.3 1.41 fun d x => min 1 (g * ∏ j, (equal65 T data c 6.3 1.41 fun _ _ => 0).ratio j d (x j))

theorem above_line {a b a' b' : ℝ} {p q : ℕ} (ha : 1.41 ≤ a) (haa : a ≤ a') (hb : 0 < b) (hb' : 0 < b')
    (h1 : (b / b') ^ q ≤ (a' / a) ^ p) (h2 : (a / 1.41) ^ p ≤ (6.3 / b) ^ q) (hq : 0 < q) :
    (log b' - log b) * (log 1.41 - log a) ≤ (log 6.3 - log b) * (log a' - log a) := by
  have ha0 : 0 < a := by linarith
  have e1 := log_le_of_pow (by positivity) h1
  have e2 := log_le_of_pow (by positivity) h2
  rw [log_div hb.ne' hb'.ne', log_div (by linarith) ha0.ne'] at e1
  rw [log_div ha0.ne' (by norm_num), log_div (by norm_num) hb.ne'] at e2
  have x0 : 0 ≤ log a - log 1.41 := sub_nonneg.2 (log_le_log (by norm_num) ha)
  have y0 : 0 ≤ log a' - log a := sub_nonneg.2 (log_le_log ha0 haa)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  refine le_of_mul_le_mul_left ?_ hq'
  nlinarith [mul_le_mul_of_nonneg_right e1 x0, mul_le_mul_of_nonneg_right e2 y0]

theorem hard_vertex : Hard 1.41 6.3 := by
  intro i
  fin_cases i
  · change (log 6.3 - log 11.2) * (log 1.41 - log 1) ≤ (log 6.3 - log 11.2) * (log 1.41 - log 1); rfl
  · change (log 3.7 - log 6.3) * (log 1.41 - log 1.41) ≤ (log 6.3 - log 6.3) * (log 2 - log 1.41); simp
  · exact above_line (a := 2) (b := 3.7) (a' := 2.58) (b' := 2.57) (p := 3) (q := 2) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact above_line (a := 2.58) (b := 2.57) (a' := 4) (b' := 1.63) (p := 4) (q := 3) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact above_line (a := 4) (b := 1.63) (a' := 8) (b' := 0.83) (p := 1) (q := 1) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact above_line (a := 8) (b := 0.83) (a' := 16) (b' := 0.455) (p := 1) (q := 1) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

variable {T : ℕ} {data : PMF D} {c : D → Fin 256 → ℤ} {ρ₁ ρ₂ : ℝ} {acc : D → (Fin T → State 11 256) → ℝ}

theorem piecesOk_equal (hT : 0 < T) : (equal65 T data c ρ₁ ρ₂ acc).PiecesOk := by
  have : (0 : ℝ) < T := by exact_mod_cast hT
  refine ⟨fun r => ?_, fun j r => one_div_pos.2 this, fun r => ?_⟩
  · simp only [equal65, width65]; split_ifs <;> norm_num
  · simp [equal65, this.ne']

theorem mldsa65_equal (hT : 0 < T) (hc : ∀ d, IsChallenge (c d)) (ht : (equal65 T data c 6.3 1.41 acc).TestOk) :
    Mldsa65 (equal65 T data c 6.3 1.41 acc) := by
  refine ⟨ht, piecesOk_equal hT, rfl, fun d => ⟨c d, hc d, rfl⟩, fun j r => ?_, fun j => ?_⟩
  · simp only [equal65]; split_ifs <;> norm_num
  have e1 : ∏ r : Fin 11 with r.val < 5, (equal65 T data c 6.3 1.41 acc).spread j r = 6.3 ^ 5 := by
    refine (prod_congr rfl (g := fun _ => (6.3 : ℝ)) fun r hr => if_pos (mem_filter.1 hr).2).trans ?_
    rw [prod_const, show #{r : Fin 11 | r.val < 5} = 5 by decide]
  have e2 : ∏ r : Fin 11 with 5 ≤ r.val, (equal65 T data c 6.3 1.41 acc).spread j r = 1.41 ^ 6 := by
    refine (prod_congr rfl (g := fun _ => (1.41 : ℝ)) fun r hr => if_neg (not_lt.2 (mem_filter.1 hr).2)).trans ?_
    rw [prod_const, show #{r : Fin 11 | 5 ≤ r.val} = 6 by decide]
  rw [e1, e2, show (1 / 6 : ℝ) = ((6 : ℕ) : ℝ)⁻¹ by norm_num, show (1 / 5 : ℝ) = ((5 : ℕ) : ℝ)⁻¹ by norm_num,
    pow_rpow_inv_natCast (by norm_num) (by norm_num), pow_rpow_inv_natCast (by norm_num) (by norm_num)]
  exact hard_vertex

theorem short_equal (hc : ∀ d, IsChallenge (c d)) : (equal65 T data c ρ₁ ρ₂ acc).ChallengesShort 49 := fun d => by
  refine ⟨by simp [equal65, row_sq (hc d)], fun v => ?_⟩
  have h : ∀ a, (∑ b, negacyclic (c d) a b * v b) ^ 2 ≤ 49 * ∑ b, negacyclic (c d) a b ^ 2 * v b ^ 2 := fun a => by
    have := sum_mul_sq_le_sq_mul_sq univ (fun b => negacyclic (c d) a b) fun b => negacyclic (c d) a b ^ 2 * v b
    have e : ∀ b, (negacyclic (c d) a b ^ 2 * v b) ^ 2 = negacyclic (c d) a b ^ 2 * v b ^ 2 := fun b => by
      linear_combination (negacyclic (c d) a b * v b ^ 2) * negacyclic_cube (hc d) a b
    simpa only [row_sq (hc d), ← mul_assoc, negacyclic_cube (hc d), e] using this
  refine (sum_le_sum fun a _ => h a).trans (le_of_eq ?_)
  rw [← mul_sum, sum_comm]
  simp_rw [← sum_mul, col_sq (hc d), ← mul_sum]; ring

theorem rpow_le_of_pow {x y X : ℝ} (hy : 0 < y) (hxy : y ≤ x) (hX : 0 ≤ X) (h : 1 ≤ y ^ 128 * X ^ 49) :
    x ^ (-(((256 : ℕ) : ℝ) / (2 * 49))) ≤ X := by
  refine (rpow_le_rpow_of_nonpos hy hxy (by norm_num)).trans ?_
  rw [← pow_le_pow_iff_left₀ (by positivity) hX (n := 49) (by norm_num), ← rpow_natCast, ← rpow_mul hy.le,
    show -(((256 : ℕ) : ℝ) / (2 * 49)) * (49 : ℕ) = -((128 : ℕ) : ℝ) by norm_num, rpow_neg hy.le, rpow_natCast,
    inv_le_iff_one_le_mul₀' (by positivity)]
  exact h

theorem moment_equal (hT : 0 < T) (hc : ∀ d, IsChallenge (c d)) (s : ℕ) {y₁ y₂ X₁ X₂ : ℝ} (h₁ : 0 < y₁) (h₂ : 0 < y₂)
    (hX₁ : 0 ≤ X₁) (hX₂ : 0 ≤ X₂) (a₁ : y₁ ≤ 1 - (s ^ 2 + s) * (6.3 ^ 2 / (1 / T * 124000 ^ 2)) * 49 ^ 2)
    (a₂ : y₂ ≤ 1 - (s ^ 2 + s) * (1.41 ^ 2 / (1 / T * 24500 ^ 2)) * 49 ^ 2) (b₁ : 1 ≤ y₁ ^ 128 * X₁ ^ 49)
    (b₂ : 1 ≤ y₂ ^ 128 * X₂ ^ 49) (j : Fin T) (d : D) :
    ∫⁻ x, ENNReal.ofReal ((equal65 T data c 6.3 1.41 acc).ratio j d x ^ (s + 1))
      ∂(equal65 T data c 6.3 1.41 acc).stateDist j ≤ ENNReal.ofReal (X₁ ^ 5 * X₂ ^ 6) := by
  have hy : ∀ r : Fin 11, (if r.val < 5 then y₁ else y₂) ≤ 1 - (s ^ 2 + s) *
      ((equal65 T data c 6.3 1.41 acc).spread j r ^ 2 / ((equal65 T data c 6.3 1.41 acc).share j r *
        (equal65 T data c 6.3 1.41 acc).width r ^ 2)) * 49 ^ 2 := fun r => by
    simp only [equal65, width65]; split_ifs; exacts [a₁, a₂]
  have hy0 : ∀ r : Fin 11, 0 < if r.val < 5 then y₁ else y₂ := fun r => by split_ifs; exacts [h₁, h₂]
  refine (Model.ratio_moment _ j d (piecesOk_equal hT) (by norm_num) (short_equal hc) s
    fun r => by linarith [hy r, hy0 r]).trans (ENNReal.ofReal_le_ofReal ?_)
  refine (prod_le_prod₀ (g := fun r => if r.val < 5 then X₁ else X₂)
    (fun r _ => rpow_nonneg ((hy0 r).le.trans (hy r)) _) fun r _ => rpow_le_of_pow (hy0 r) (hy r) ?_ ?_).trans ?_
  · split_ifs; exacts [hX₁, hX₂]
  · split_ifs; exacts [b₁, b₂]
  · rw [prod_ite, prod_const, prod_const, show #{r : Fin 11 | r.val < 5} = 5 by decide,
      show #{r : Fin 11 | ¬r.val < 5} = 6 by decide]

theorem error_le {a b ε : ℝ} {s : ℕ} (hs : 0 < s) (ha : 0 ≤ a) (h : a / (2.7182818283 * s) ^ 2 ≤ ε * b) :
    a / (exp 1 * s) ^ 2 ≤ ε * b := by
  have : (0 : ℝ) < s := by exact_mod_cast hs
  refine le_trans ?_ h
  gcongr; exact exp_one_gt_d9.le

theorem one_div_le_ofReal {N : ℕ} (hN : 0 < N) {a : ℝ} (h : 1 / (N : ℝ) ≤ a) : 1 / (N : ℝ≥0∞) ≤ ENNReal.ofReal a := by
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h)
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hN), ENNReal.ofReal_one, ENNReal.ofReal_natCast]

theorem local_ok (hT : 0 < T) (hc : ∀ d, IsChallenge (c d)) {g μ : ℝ} {s N : ℕ} (hg : 0 ≤ g) (hs : 0 < s) (hμ0 : 0 ≤ μ)
    (hμ : ∀ j d, ∫⁻ x, ENNReal.ofReal ((local65 T data c g).ratio j d x ^ (s + 1))
      ∂(local65 T data c g).stateDist j ≤ ENNReal.ofReal μ)
    (he : g ^ (s + 1) * μ / (2.7182818283 * s) ^ 2 ≤ 1 / 2 ^ 64 * (g - g ^ (s + 1) * μ)) (hN : 0 < N)
    (h0 : 0 ≤ g - g ^ (s + 1) * μ) (hp : 1 / (N : ℝ) ≤ (g - g ^ (s + 1) * μ) ^ T) :
    Mldsa65 (local65 T data c g) ∧ (local65 T data c g).KeyFree (1 / 2 ^ 64) ∧
      1 / (N : ℝ≥0∞) ≤ (local65 T data c g).passHonest := by
  obtain ⟨h1, h2, h3⟩ := Model.localCut (M := local65 T data c g) (piecesOk_equal hT) hg hs (by norm_num) hμ0
    (fun _ _ => rfl) hμ (error_le hs (by positivity) he)
  exact ⟨mldsa65_equal hT hc h1, h2, (one_div_le_ofReal hN hp).trans ((ENNReal.ofReal_pow h0 T).trans_le h3)⟩

theorem joint_ok (hT : 0 < T) (hc : ∀ d, IsChallenge (c d)) {g μ : ℝ} {s N : ℕ} (hg : 0 ≤ g) (hs : 0 < s) (hμ0 : 0 ≤ μ)
    (hμ : ∀ j d, ∫⁻ x, ENNReal.ofReal ((joint65 T data c g).ratio j d x ^ (s + 1))
      ∂(joint65 T data c g).stateDist j ≤ ENNReal.ofReal μ)
    (he : g ^ (s + 1) * μ ^ T / (2.7182818283 * s) ^ 2 ≤ 1 / 2 ^ 64 * (g - g ^ (s + 1) * μ ^ T)) (hN : 0 < N)
    (hp : 1 / (N : ℝ) ≤ g - g ^ (s + 1) * μ ^ T) :
    Mldsa65 (joint65 T data c g) ∧ (joint65 T data c g).KeyFreeChecked (1 / 2 ^ 64) ∧
      1 / (N : ℝ≥0∞) ≤ (joint65 T data c g).passHonest := by
  obtain ⟨h1, h2, h3⟩ := Model.jointCut (M := joint65 T data c g) (piecesOk_equal hT) hg hs (by norm_num) hμ0
    (fun _ _ => rfl) hμ (error_le hs (by positivity) he)
  exact ⟨mldsa65_equal hT hc h1, h2, (one_div_le_ofReal hN hp).trans h3⟩

/-- The local cut meets the hypotheses, and passes once in 250, 15,200 and 1,950,000 attempts. -/
theorem witness (data : PMF D) (c : D → Fin 256 → ℤ) (hc : ∀ d, IsChallenge (c d)) :
    (Mldsa65 (local65 9 data c 0.5429) ∧ (local65 9 data c 0.5429).KeyFree (1 / 2 ^ 64) ∧
      1 / ((250 : ℕ) : ℝ≥0∞) ≤ (local65 9 data c 0.5429).passHonest) ∧
    (Mldsa65 (local65 13 data c 0.477) ∧ (local65 13 data c 0.477).KeyFree (1 / 2 ^ 64) ∧
      1 / ((15200 : ℕ) : ℝ≥0∞) ≤ (local65 13 data c 0.477).passHonest) ∧
    (Mldsa65 (local65 17 data c 0.4267) ∧ (local65 17 data c 0.4267).KeyFree (1 / 2 ^ 64) ∧
      1 / ((1950000 : ℕ) : ℝ≥0∞) ≤ (local65 17 data c 0.4267).passHonest) := by
  refine ⟨local_ok (s := 86) ?_ hc ?_ ?_ ?_ (moment_equal ?_ hc 86 (y₁ := 0.5826) (y₂ := 0.4645) (X₁ := 4.102)
      (X₂ := 7.412) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_ ?_,
    local_ok (s := 72) ?_ hc ?_ ?_ ?_ (moment_equal ?_ hc 72 (y₁ := 0.5765) (y₂ := 0.4566) (X₁ := 4.216)
      (X₂ := 7.752) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_ ?_,
    local_ok (s := 63) ?_ hc ?_ ?_ ?_ (moment_equal ?_ hc 63 (y₁ := 0.5751) (y₂ := 0.4549) (X₁ := 4.243)
      (X₂ := 7.828) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_ ?_⟩ <;> norm_num

/-- Under checked inputs the joint cut passes once in 5, 11 and 22 attempts, more often than the bound allows. -/
theorem control_checked (data : PMF D) (c : D → Fin 256 → ℤ) (hc : ∀ d, IsChallenge (c d)) :
    (Mldsa65 (joint65 9 data c 0.2032) ∧ (joint65 9 data c 0.2032).KeyFreeChecked (1 / 2 ^ 64) ∧
      1 / ((5 : ℕ) : ℝ≥0∞) ≤ (joint65 9 data c 0.2032).passHonest) ∧
    (Mldsa65 (joint65 13 data c 0.0988) ∧ (joint65 13 data c 0.0988).KeyFreeChecked (1 / 2 ^ 64) ∧
      1 / ((11 : ℕ) : ℝ≥0∞) ≤ (joint65 13 data c 0.0988).passHonest) ∧
    (Mldsa65 (joint65 17 data c 0.0474) ∧ (joint65 17 data c 0.0474).KeyFreeChecked (1 / 2 ^ 64) ∧
      1 / ((22 : ℕ) : ℝ≥0∞) ≤ (joint65 17 data c 0.0474).passHonest) := by
  refine ⟨joint_ok (s := 43) ?_ hc ?_ ?_ ?_ (moment_equal ?_ hc 43 (y₁ := 0.8944) (y₂ := 0.8645) (X₁ := 1.339)
      (X₂ := 1.463) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_,
    joint_ok (s := 31) ?_ hc ?_ ?_ ?_ (moment_equal ?_ hc 31 (y₁ := 0.92) (y₂ := 0.8974) (X₁ := 1.244)
      (X₂ := 1.327) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_,
    joint_ok (s := 24) ?_ hc ?_ ?_ ?_ (moment_equal ?_ hc 24 (y₁ := 0.9367) (y₂ := 0.9188) (X₁ := 1.187)
      (X₂ := 1.248) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_⟩ <;> norm_num

/-- With key parts of width 0, the test that always passes is key-free with no error. -/
theorem control_narrow (hT : 0 < T) (data : PMF D) (c : D → Fin 256 → ℤ) :
    (equal65 T data c 0 0 fun _ _ => 1).TestOk ∧ (equal65 T data c 0 0 fun _ _ => 1).PiecesOk ∧
      (equal65 T data c 0 0 fun _ _ => 1).KeyFree 0 ∧ (equal65 T data c 0 0 fun _ _ => 1).passHonest = 1 := by
  set M := equal65 T data c 0 0 fun _ _ => 1
  have ht : M.TestOk := fun d => ⟨measurable_const, fun _ => ⟨zero_le_one, le_rfl⟩⟩
  refine ⟨ht, piecesOk_equal hT, fun j B _ _ => ⟨fun _ p => M.pieceDensity j p.2,
    fun _ => (M.measurable_pieceDensity j).comp measurable_snd, ?_⟩, ?_⟩
  · have hk : ∀ᵐ u ∂M.keyDist j, u = 0 := by
      refine Measure.ae_eq_pi (f := fun _ a => a) (f' := fun _ _ => 0) fun i => ?_
      simp only [M, equal65, ite_self]; simp [Filter.EventuallyEq]
    have : ∀ d x, ∫⁻ u, ∫⁻ z, ENNReal.ofReal (hell (M.passDensity j d x u z) (M.pieceDensity j z)) ∂volume
        ∂M.keyDist j = 0 := fun d x => by
      refine (lintegral_congr_ae (hk.mono fun u hu => ?_)).trans lintegral_zero
      have : M.mul d 0 = 0 := by funext i; simp [Model.mul]
      simp [hu, Model.passDensity, this, hell, show M.acc d = fun _ => 1 from rfl]
    simp [Model.simError, Common.mean, this]
  · refine le_antisymm (Model.pass_le_one ht M.allowed_honest) (Model.le_mean fun d => ?_)
    simp [Model.playDist_honest, show M.acc d = fun _ => 1 from rfl]

end LowerBounds.Reject.Gauss
