import PackedResponses.Statement.Grid
import PackedResponses.Proof.Masses
import PackedResponses.Proof.Bayes
/-! # The draw on a grid, and the figures -/
set_option exponentiation.threshold 10000
set_option linter.constructorNameAsVariable false
noncomputable section
namespace PackedResponses.Proof
open Classical Finset Function Real Common Common.Gauss Common.Smoothing
open scoped ENNReal

/-- The sum of the normal density over the integers. -/
def total (σ u : ℝ) : ℝ := theta σ u / (σ * √(2 * π))
theorem total_pos {σ : ℝ} (h : 0 < σ) (u : ℝ) : 0 < total σ u := div_pos (theta_pos h u) (by positivity)
theorem gauss_total {σ : ℝ} (h : 0 < σ) (u : ℝ) (x : ℤ) : gauss σ u x * .ofReal (total σ u) = .ofReal (density σ (x - u)) := by
  have := theta_pos h u
  rw [gauss_apply h.ne', ← ENNReal.ofReal_mul (div_nonneg (rho_pos _ _).le this.le), total, div_mul_div_cancel₀ this.ne']
  rfl
theorem normaliser_eq {σ : ℝ} (h : 0 < σ) (d : ℕ) (u : ℝ) (a : Fq) :
    normaliser d σ u a = (gauss σ u).toOuterMeasure {x | OnGrid d (a + x)} * .ofReal (total σ u) := by
  rw [PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun x => ?_
  by_cases c : OnGrid d (a + x) <;> simp [Set.indicator, c, gauss_total h]
theorem each_given {β : Type} {n : ℕ} (p : Fin n → PMF β) (T : Fin n → β → Prop) (h : ∀ i, (p i).toOuterMeasure {x | T i x} ≠ 0)
    (ψ : (Fin n → β) → ℝ≥0∞) : (∏ i, (p i).toOuterMeasure {x | T i x}) * mean (each n fun i => given (p i) (T i)) ψ =
      mean (each n p) fun x => ind (∀ i, T i (x i)) * ψ x := by
  rw [mean, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun x => ?_
  rw [← mul_assoc, ← mul_assoc, each_apply, each_apply, ← prod_mul_distrib]
  congr 1
  rw [prod_congr rfl (g := fun i => if T i (x i) then p i (x i) else 0) fun i _ => by
    rw [given_apply (h i), mul_left_comm, ENNReal.mul_inv_cancel (h i) (event_ne_top _ _), mul_one]]
  by_cases c : ∀ i, T i (x i)
  · rw [ind_pos c, mul_one]; exact prod_congr rfl fun i _ => if_pos (c i)
  · obtain ⟨i, hi⟩ := not_forall.1 c
    rw [ind_neg c, mul_zero]; exact prod_eq_zero (mem_univ i) (if_neg hi)
theorem card_grid {L d : ℕ} (h : L * d = 523776) : #{a : Fq | OnGrid d a} = 16 * L := by
  have d0 : 0 < d := Nat.pos_of_ne_zero fun e => by simp [e] at h
  have lt {k : ℕ} : d * k < 8380416 ↔ k < 16 * L := by
    rw [show 8380416 = d * (16 * L) by nlinarith]; exact Nat.mul_lt_mul_left d0
  rw [← card_range (16 * L)]
  refine (card_bij (fun k _ => ((d * k : ℕ) : Fq)) (fun k hk => ?_) (fun k hk k' hk' e => ?_) fun a ha => ?_).symm
  · have := lt.2 (mem_range.1 hk)
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rw [OnGrid, ZMod.val_cast_of_lt (show _ < 8380417 by omega)]
    exact ⟨dvd_mul_right _ _, this⟩
  · have a := lt.2 (mem_range.1 hk); have b := lt.2 (mem_range.1 hk')
    have := congrArg ZMod.val e
    rw [ZMod.val_cast_of_lt (show _ < 8380417 by omega), ZMod.val_cast_of_lt (show _ < 8380417 by omega)] at this
    exact Nat.eq_of_mul_eq_mul_left d0 this
  · obtain ⟨⟨k, hk⟩, b⟩ := (mem_filter.1 ha).2
    exact ⟨k, mem_range.2 (lt.1 (hk ▸ b)), by rw [← hk, ZMod.natCast_zmod_val]⟩
theorem keep_le {d : ℕ} {σ₂ N : ℝ} {u : Vec 5 ℝ × Vec 6 ℝ} (h : ∀ ι a, normaliser d σ₂ (u.2 ι) a ≤ .ofReal N) (A : Mat) (t y) :
    keep d σ₂ N A u t y ≤ 1 := prod_le_one' fun ι _ => ENNReal.div_le_of_le_mul (by rw [one_mul]; exact h ι _)
theorem first_total {σ : ℝ} (h : 1183 ≤ σ) {n : ℕ} (hn : (n : ℝ) = 1280) (u : Fin n → ℝ) :
    1 - 1 / 2 ^ 110 ≤ ∏ i, total σ (u i) ∧ ∏ i, total σ (u i) ≤ 1 + 1 / 2 ^ 110 := by
  have d := delta_wide; have d0 := delta_nonneg 1183
  have c : 0 < σ * √(2 * π) := by have : 0 < σ := by linarith
                                  positivity
  have b i := theta_mem (by norm_num) h (u i)
  have up := pow_up n d0 (by rw [hn]; linarith); have down := pow_down n (show delta 1183 ≤ 1 by linarith)
  rw [hn] at up down
  constructor
  · refine le_trans (by linarith) (down.trans ((prod_const _).trans (by simp) |>.ge.trans (prod_le_prod₀ (fun i _ => by linarith)
      fun i _ => (le_div_iff₀' c).2 (b i).1)))
  · refine (prod_le_prod₀ (fun i _ => (total_pos (by linarith) _).le) fun i _ => (div_le_iff₀' c).2 (b i).2).trans ?_
    rw [prod_const, card_univ, Fintype.card_fin]
    nlinarith

theorem grid : Grid := by
  intro L d σ₁ σ₂ N A u t hL h₁ h₂ N0 hN
  have s₁ : 0 < σ₁ := by linarith
  set Q := indep₂ (fun i => gauss σ₁ (u.1 i)) fun ι => gauss σ₂ (u.2 ι)
  let c : ℝ≥0∞ := ∏ ι, .ofReal (total σ₂ (u.2 ι)) / .ofReal N
  have hc : c = .ofReal ((∏ ι, total σ₂ (u.2 ι)) / N ^ (6 * 256)) := by
    simp only [c, ← ENNReal.ofReal_div_of_pos N0]
    rw [← ENNReal.ofReal_prod_of_nonneg fun ι _ => (div_pos (total_pos h₂ _) N0).le, prod_div_distrib, prod_const, card_univ,
      Fintype.card_fin]
  have Z2 : 0 < ∏ ι, total σ₂ (u.2 ι) := prod_pos fun ι _ => total_pos h₂ _
  have c0 : c ≠ 0 := hc ▸ (ENNReal.ofReal_pos.2 (div_pos Z2 (pow_pos N0 _))).ne'
  have ne (a : Fq) ι : (gauss σ₂ (u.2 ι)).toOuterMeasure {x | OnGrid d (a + x)} ≠ 0 := event_ne_zero_iff.2 ⟨-a.val, by
    simp [OnGrid], by
      rw [PMF.mem_support_iff, gauss_apply h₂.ne']
      exact (ENNReal.ofReal_pos.2 (div_pos (rho_pos _ _) (theta_pos h₂ _))).ne'⟩
  have main (φ : Pair → ℝ≥0∞) : mean (first σ₁ u) (keep d σ₂ N A u t) * mean (gridDraw d σ₁ σ₂ N A u t) φ =
      c * mean Q fun y => ind (∀ ι, OnGrid d ((image A y - t) ι)) * φ y := by
    rw [gridDraw, mean_bind, mul_mean_kept _ (keep_le hN A t), mean_indep₂, ← mean_mul]
    refine congrArg _ (funext fun y => ?_)
    rw [mean_map', keep]
    simp only [normaliser_eq h₂, mul_div_assoc, prod_mul_distrib]
    rw [mul_comm _ c, mul_assoc, each_given _ (fun ι (x : ℤ) => OnGrid d ((A.app (modq y) - t) ι + x)) fun ι => ne _ ι]
    simp only [Common.image, add_sub_right_comm, Pi.add_apply, modq]
  have rate := main fun _ => 1
  simp only [mean_const, mul_one, mean_ind] at rate
  have E0 : Q.toOuterMeasure {y | ∀ ι, OnGrid d ((image A y - t) ι)} ≠ 0 := fun e => by
    rw [e, mul_zero, mean, ENNReal.tsum_eq_zero] at rate
    obtain ⟨y, hy⟩ := (first σ₁ u).support_nonempty
    refine mul_ne_zero hy (prod_ne_zero_iff.2 fun ι _ => ENNReal.div_ne_zero.2 ⟨?_, ENNReal.ofReal_ne_top⟩) (rate y)
    rw [normaliser_eq h₂]; exact mul_ne_zero (ne _ ι) (ENNReal.ofReal_pos.2 (total_pos h₂ _)).ne'
  have law : gridDraw d σ₁ σ₂ N A u t = given Q fun y => ∀ ι, OnGrid d ((image A y - t) ι) := ext_mean fun φ => by
    refine (ENNReal.mul_right_inj (rate ▸ mul_ne_zero c0 E0) (mean_ne_top _ (keep_le hN A t))).1 ?_
    rw [main, rate, mul_assoc, mul_given]
  refine ⟨law, fun τ₁ t₁ τ₂ t₂ even => ?_⟩
  obtain ⟨lo1, hi1⟩ := first_total h₁ (n := 5 * 256) (by norm_num) u.1
  let r (w : Vec 6 Fq) := (Q.toOuterMeasure {y | image A y - t = w}).toReal
  have coset w : r w * ((∏ i, total σ₁ (u.1 i)) * ∏ ι, total σ₂ (u.2 ι)) = cosetMass A (fun _ => σ₁, fun _ => σ₂) u (w + t) := by
    simp only [r]
    rw [PMF.toOuterMeasure_apply, ENNReal.tsum_toReal_eq fun y => ne_top_of_le_ne_top (Q.apply_ne_top y) (Set.indicator_le_self _ _ y),
      ← tsum_mul_right]
    refine tsum_congr fun y => ?_
    by_cases e : image A y = w + t
    · have one {σ : ℝ} (h : 0 < σ) (v : ℝ) (x : ℤ) : (gauss σ v x).toReal * total σ v = density σ (x - v) := by
        have := congrArg ENNReal.toReal (gauss_total h v x)
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (total_pos h v).le, ENNReal.toReal_ofReal (r := density σ (x - v)) (div_nonneg (exp_pos _).le (mul_nonneg h.le (sqrt_nonneg _)))] at this
      rw [if_pos e, Set.indicator_of_mem (s := {y | Common.image A y - t = w}) (sub_eq_iff_eq_add.2 e), indep₂_apply, ENNReal.toReal_mul, ENNReal.toReal_prod,
        ENNReal.toReal_prod, mul_mul_mul_comm, ← prod_mul_distrib, ← prod_mul_distrib]
      simp only [one s₁, one h₂]
    · rw [if_neg e, Set.indicator_of_notMem (s := {y | Common.image A y - t = w}) fun z => e (sub_eq_iff_eq_add.1 z), ENNReal.toReal_zero, zero_mul]
  let G := Fintype.piFinset fun _ : Fin (6 * 256) => ({a | OnGrid d a} : Finset Fq)
  have sum : (Q.toOuterMeasure {y | ∀ ι, OnGrid d ((image A y - t) ι)}).toReal = ∑ w ∈ G, r w := by
    simp only [r, ← mean_ind]
    rw [← ENNReal.toReal_sum fun _ _ => mean_ind_ne_top _ _, ← mean_sum]
    refine congrArg (fun g => (mean Q g).toReal) (funext fun y => ?_)
    by_cases e : ∀ ι, OnGrid d ((image A y - t) ι)
    · rw [ind_pos e, sum_eq_single_of_mem (image A y - t) (Fintype.mem_piFinset.2 fun ι => mem_filter.2 ⟨mem_univ _, e ι⟩) fun w _ h => ind_neg h.symm, ind_pos rfl]
    · rw [ind_neg e, sum_eq_zero fun w hw => ind_neg fun z : Common.image A y - t = w => e fun ι => z ▸ (mem_filter.1 (Fintype.mem_piFinset.1 hw ι)).2]
  have card : (#G : ℝ) = (16 * L : ℝ) ^ 1536 := by
    rw [Fintype.card_piFinset, prod_const, card_grid hL, card_univ, Fintype.card_fin]; push_cast; rfl
  have bd w := abs_le.1 (even (fun _ => σ₁, fun _ => σ₂) u (fun _ => t₁) (fun _ => t₂) (w + t))
  simp only [← coset] at bd
  have L0 : (0 : ℝ) < (16 * L : ℝ) ^ 1536 := pow_pos (by
    have : L ≠ 0 := fun e => by simp [e] at hL
    positivity) _
  have q0 : (0 : ℝ) < (q : ℝ) ^ 1536 := by positivity
  have M0 : (0 : ℝ) < N ^ 1536 := pow_pos N0 _
  have R0 := ENNReal.toReal_pos E0 (event_ne_top _ _)
  have γ : (mean (first σ₁ u) (keep d σ₂ N A u t)).toReal = (∏ ι, total σ₂ (u.2 ι)) / N ^ 1536 * ∑ w ∈ G, r w := by
    rw [rate, ENNReal.toReal_mul, hc, ENNReal.toReal_ofReal (div_pos Z2 M0).le, sum]
  have mass w (hw : ∀ ι, OnGrid d (w ι)) : (((Common.image A · - t) <$> gridDraw d σ₁ σ₂ N A u t) w).toReal = r w / ∑ w ∈ G, r w := by
    rw [← sum, eq_div_iff R0.ne', ← ENNReal.toReal_mul, mul_comm, ← mean_ind_eq, mean_map', law, mul_given]
    simp only [r, ← mean_ind]
    refine congrArg (fun g => (mean Q g).toReal) (funext fun y => ?_)
    by_cases e : image A y - t = w
    · rw [ind_pos e, ind_pos (e ▸ hw), one_mul]
    · rw [ind_neg e, mul_zero]
  have lo := card_nsmul_le_sum G _ _ fun w _ => (bd w).1
  have hi := sum_le_card_nsmul G _ _ fun w _ => (bd w).2
  rw [sum_sub_distrib, ← mul_sum, ← sum_mul, sum_const, nsmul_eq_mul, nsmul_eq_mul, card] at lo hi
  rw [sum] at R0
  simp only [γ, div_pow, mul_pow (q : ℝ), es]
  generalize (16 * L : ℝ) ^ 1536 = g at *
  generalize (q : ℝ) ^ 1536 = P at *
  generalize N ^ 1536 = M at *
  generalize ∏ i, total σ₁ (u.1 i) = Z₁ at *
  generalize ∏ ι, total σ₂ (u.2 ι) = Z₂ at *
  refine ⟨fun w hw => ?_, ?_⟩
  · rw [mass w hw]
    have a := (bd w).1; have b := (bd w).2
    generalize r w = x at *
    generalize ∑ w ∈ G, r w = R at *
    have k : 0 < P * (Z₁ * Z₂) := by have : 0 < Z₁ := by linarith
                                     positivity
    rw [one_div_div, div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) R0, div_le_div_iff₀ R0 (by norm_num)]
    constructor <;> refine le_of_mul_le_mul_left ?_ k <;> nlinarith
  · generalize ∑ w ∈ G, r w = R at *
    have k : 0 < Z₂ * R * P := by positivity
    rw [div_div, div_mul_eq_mul_div, div_mul_div_comm, div_le_div_iff₀ (by positivity) M0, div_le_div_iff₀ M0 (by positivity),
      ← mul_div_assoc, mul_div_assoc', le_div_iff₀ (by norm_num)]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left lo1 k.le, mul_le_mul_of_nonneg_left hi1 k.le]

theorem wide_diag {p : ℕ} {σ₁ σ₂ : ℝ} (h₁ : 1183 ≤ σ₁) (h₂ : 1183 ≤ σ₂) (h : 1.37 * p ≤ σ₁) : Wide p (diag σ₁ σ₂) := by
  constructor
  · rw [diag, ← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub]
    refine Matrix.PosSemidef.diagonal ?_
    rintro (i | i) <;> simp <;> nlinarith
  · rw [diag, Matrix.toBlocks₁₁_diagonal, ← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub]
    refine Matrix.PosSemidef.diagonal fun i => ?_
    simpa using pow_le_pow_left₀ (by positivity) h 2
theorem plain_diag {σ₁ σ₂ : ℝ} (h₁ : 0 < σ₁) (h₂ : 0 < σ₂) : plain (diag σ₁ σ₂) 0 = gauss₂ σ₁ σ₂ := by
  have inv : (diag σ₁ σ₂)⁻¹ = Matrix.diagonal (Sum.elim (fun _ => (σ₁ ^ 2)⁻¹) fun _ => (σ₂ ^ 2)⁻¹) := Matrix.inv_eq_right_inv (by
    rw [diag, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext k; cases k <;> simp [h₁.ne', h₂.ne'])
  let c : ℝ≥0∞ := (∏ _i : Fin (5 * 256), .ofReal (theta σ₁ 0)) * ∏ _i : Fin (6 * 256), .ofReal (theta σ₂ 0)
  have one {σ : ℝ} (h : 0 < σ) (x : ℤ) : gauss σ 0 x * .ofReal (theta σ 0) = .ofReal (exp (-((x : ℝ) * ((σ ^ 2)⁻¹ * x)) / 2)) := by
    have := theta_pos h 0
    rw [gauss_apply h.ne', ← ENNReal.ofReal_mul (div_nonneg (rho_pos _ _).le this.le), div_mul_cancel₀ _ this.ne', rho]
    congr 2; field_simp; ring
  have e y : weight (diag σ₁ σ₂) 0 y = gauss₂ σ₁ σ₂ y * c := by
    rw [gauss₂_apply, mul_mul_mul_comm, ← prod_mul_distrib, ← prod_mul_distrib]
    simp only [one h₁, one h₂]
    rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le, ← ENNReal.ofReal_prod_of_nonneg fun _ _ => (exp_pos _).le,
      ← ENNReal.ofReal_mul (prod_nonneg fun _ _ => (exp_pos _).le), ← exp_sum, ← exp_sum, ← exp_add, weight, inv, sub_zero,
      dotProduct, Fintype.sum_sum_type, neg_add, add_div, ← sum_neg_distrib, ← sum_neg_distrib, sum_div, sum_div]
    simp only [Matrix.mulVec_diagonal, flat, Sum.elim_inl, Sum.elim_inr]
  have c0 : c ≠ 0 := mul_ne_zero (prod_ne_zero_iff.2 fun _ _ => (ENNReal.ofReal_pos.2 (theta_pos h₁ 0)).ne')
    (prod_ne_zero_iff.2 fun _ _ => (ENNReal.ofReal_pos.2 (theta_pos h₂ 0)).ne')
  have ct : c ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top)
    (ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top)
  have s : tsum (weight (diag σ₁ σ₂) 0) = c := by rw [funext e, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  ext y
  rw [plain, dif_pos (s ▸ ⟨c0, ct⟩), PMF.normalize_apply, s, e, mul_assoc, ENNReal.mul_inv_cancel c0 ct, mul_one]
theorem gridFits : GridFits := fun σ₁ σ₂ h₁ h₂ => by
  have e := plain_diag (σ₁ := σ₁) (σ₂ := σ₂) (by linarith) (by linarith)
  refine ⟨e, fun p L d N A hp hL N0 hN even => ?_⟩
  refine ⟨wide_diag h₁ h₂ hp, fun y => ?_, ?_⟩
  · dsimp only
    refine keep_le (fun _ a => ?_) A 0 y.1
    simpa only [Prod.snd_zero, Pi.zero_apply] using hN a
  have := ((grid L d σ₁ σ₂ N A 0 0 hL h₁ (by linarith) N0 fun _ a => by
    simpa only [Prod.snd_zero, Pi.zero_apply] using hN a).2 _ le_rfl _ le_rfl even).2.1
  refine (ENNReal.ofReal_le_of_le_toReal this).trans_eq ?_
  simp only [e]
  exact ((mean_indep₂ (fun _ => gauss σ₁) (fun _ => gauss σ₂) _).trans (by simp only [mean_const]; rfl)).symm

theorem gridFigures : GridFigures := by
  have e1 : 1 ≤ es := by unfold es; norm_num
  have e2 : es ≤ 1.0001 := by unfold es; norm_num
  have c : cost (0.06 / es) ≤ 1.4145 / 2 ^ 83 / 0.06 := by
    rw [cost, div_div_eq_mul_div]; gcongr; nlinarith [le_825.2, le_825.1]
  refine ⟨fun L hL => ?_, ?_, c.trans ?_, by linarith⟩
  · have L0 : (22 : ℝ) ≤ L := by exact_mod_cast hL
    have : ((L + 2) / (16 * L) : ℝ) ≤ 3 / 44 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) this _) (by positivity)) ?_
    rw [div_pow, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (by decide +kernel : 2 ^ 48 * 3 ^ 1536 * 2 ^ 5900 < 1 * 44 ^ 1536)
  · have a : 0.0599 ≤ 0.06 / es := by rw [le_div_iff₀ (by linarith)]; linarith
    have b : 0.06 / es ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    refine lt_of_le_of_lt (pow_le_pow_left₀ (by linarith) (show _ ≤ exp (-0.0599) by linarith [add_one_le_exp (-0.0599)]) _) ?_
    rw [← exp_nat_mul, show (1 / 2 ^ 700 : ℝ) = exp (-((700 : ℕ) * log 2)) by rw [exp_neg, exp_nat_mul, exp_log two_pos, one_div]]
    exact exp_lt_exp.2 (by have := log_two_lt_d9; push_cast; linarith)
  · rw [show (-78.4 : ℝ) = (3 : ℕ) / (5 : ℕ) - (79 : ℕ) by norm_num, rpow_split]
    linarith [two_rpow (a := 3) (b := 5) (c := 1.5) (by norm_num) (by norm_num) (by norm_num)]
theorem figures : Figures := by
  have c : cost (1 - 1 / 2 ^ 12) ≤ 1.415 / 2 ^ 83 := by rw [cost, div_le_iff₀ (by norm_num)]; linarith [le_825.2]
  refine ⟨?_, by unfold calls; decide +kernel, fun N hN f n hn => ?_, fun K hK c hc => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    constructor <;> linarith
  · by_cases h : f ≤ 17
    · exact (by unfold calls; decide +kernel : ∀ N ≤ 17, ∀ f ≤ 17, ∀ n ≤ N, calls N f n < 2 ^ 17) N hN f h n hn
    · rw [calls, Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]; norm_num
  · calc 2 ^ 68 * K * c ≤ 2 ^ 68 * K * 2 ^ 17 := by gcongr
      _ < 2 ^ 68 * 2 ^ 13 * 2 ^ 17 := by gcongr
      _ = 2 ^ 98 := by norm_num
end PackedResponses.Proof
