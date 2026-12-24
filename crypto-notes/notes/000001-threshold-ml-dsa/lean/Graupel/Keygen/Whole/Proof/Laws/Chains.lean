import Graupel.Keygen.Whole.Proof.Laws.Plan
import Graupel.Proof.RoundTable
import Common.Tools.Product
/-! # Key generation: the table samplers against exact Gaussians, and the rounding of Γ -/
noncomputable section
namespace Graupel.Keygen.Whole
open Classical Finset Function Common Real
open Common.Hop.Moment (ex ex_add)
open Graupel.Proof Graupel.Proof.Games
open Graupel.Proof.Games.Engine (Near norm2 norm2_snoc near_snoc J D)
open Graupel.Proof.Flood (ex_mono ex_sum)
open scoped ENNReal

namespace Samplers
variable {ι β γ : Type} [Fintype ι]

/-! ## Independent draws -/
theorem indep_eq (p : ι → PMF β) : indep p = Subgaussian.pi p := PMF.ext (indep_apply p)
theorem ratio_indep {p p' : ι → PMF β} {u : ℝ} (n : ℕ) (hn : Nat.card ι ≤ n) (hu : 0 ≤ u)
    (h : ∀ i, RatioLe (ex u) (p i) (p' i)) : RatioLe (ex (n * u)) (indep p) (indep p') := fun x => by
  have e : ∏ _i : ι, ex u ≤ ex (n * u) := by
    rw [← ex_sum, sum_const, card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
    exact ex_mono (by gcongr)
  rw [indep_apply, indep_apply]
  exact (prod_le_prod' fun i _ => h i (x i)).trans (by rw [prod_mul_distrib]; gcongr)
theorem ratio_each {n : ℕ} {p p' : PMF β} {u : ℝ} (h : RatioLe (ex u) p p') :
    RatioLe (ex (n * u)) (each n fun _ => p) (each n fun _ => p') := by
  have := ratioLe_each n (fun _ => p) (fun _ => p') (fun _ => ex u) fun _ => h
  rwa [← ex_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
theorem mem_indep {p : ι → PMF β} {x : ι → β} (h : x ∈ (indep p).support) (i : ι) : x i ∈ (p i).support := by
  rw [PMF.mem_support_iff, indep_apply, prod_ne_zero_iff] at h; exact h i (mem_univ i)
theorem mem_each {n : ℕ} {p : Fin n → PMF β} {x : Fin n → β} (h : x ∈ (each n p).support) (i : Fin n) : x i ∈ (p i).support := by
  rw [PMF.mem_support_iff, each_apply, prod_ne_zero_iff] at h; exact h i (mem_univ i)

/-! ## One value -/
/-- The cost of one draw or one join. -/
def unit : ℝ := 1 / 2 ^ 104
theorem unit_pos : 0 < unit := by unfold unit; positivity
theorem le_unit {F x : ℝ} (h : F ≤ 1 + 2 ^ x) (hx : x ≤ -104) : F ≤ exp unit := by
  have : (2 : ℝ) ^ x ≤ unit := (rpow_le_rpow_of_exponent_le one_le_two hx).trans_eq (by
    rw [rpow_neg (by norm_num), unit, one_div]; norm_num)
  linarith [add_one_le_exp unit]
theorem near_append {p : PMF ℤ} {s G : ℝ} (hs : 6.8542 ≤ s) (hp : Near p s G) : ∀ (named ws : List ℕ) (F : ℝ),
    Near (weightedSum p ws) (chainDeviation s ws) F → 1 ≤ norm2 ws →
    (∀ k ∈ named, norm2 ws + k ^ 2 ≤ 6.8542 ^ 2 * norm2 ws) →
    Near (weightedSum p (ws ++ named)) (chainDeviation s (ws ++ named)) (F * (G * J (s / 6.8542)) ^ named.length)
  | [], ws, F, h, _, _ => by simpa using h
  | k :: named, ws, F, h, h1, hk => by
    have := near_append hs hp named (ws ++ [k]) _ (near_snoc hs hp h h1 (hk k (by simp)))
      (by rw [norm2_snoc]; nlinarith [sq_nonneg (k : ℝ)]) fun j hj => by
        rw [norm2_snoc]; nlinarith [sq_nonneg (k : ℝ), hk j (by simp [hj])]
    rw [List.append_assoc] at this
    exact this.mono (le_of_eq (by rw [List.length_cons]; ring))
/-- A chain costs at most two units for each weight. -/
theorem ratio_chain (i : ℕ) (named : List ℕ) (n : ℕ) (h : ∀ k ∈ named, k ≤ chainWeight (i + 2))
    (hn : 2 * (i + 1 + named.length) ≤ n) : RatioLe (ex (n * unit)) (chain (i + 1) named) (gauss (width (i + 1) named)) := by
  obtain ⟨c1, -, c3⟩ := Engine.constants
  have hp := (Engine.draw_near 13.2 155 16 (by norm_num)).mono (le_unit c1 (by norm_num))
  have hJ := le_unit c3 (by norm_num)
  have J0 := zero_le_one.trans (Engine.one_le_J (13.2 / 6.8542))
  have := near_append (by norm_num) hp named _ _ (Engine.chain_near (by norm_num) hp i) (Engine.chain_norm i).1 fun k hk => by
    have : (k : ℝ) ^ 2 ≤ chainWeight (i + 2) ^ 2 := by exact_mod_cast Nat.pow_le_pow_left (h k hk) 2
    linarith [(Engine.chain_norm i).2]
  refine this.mono (le_trans (b := exp unit ^ (i + 1) * exp unit ^ i * (exp unit * exp unit) ^ named.length) (by gcongr) ?_)
  rw [← pow_two, ← pow_mul, ← pow_add, ← pow_add, exp_nat_mul]
  exact pow_le_pow_right₀ (one_le_exp unit_pos.le) (by omega)
/-- The table of variance 25.92, cut at 60. -/
theorem small_le : D (√25.92) 60 16 ≤ exp unit := by
  have e : √25.92 ^ 2 = 25.92 := sq_sqrt (by norm_num)
  have lo : 5 ≤ √25.92 := le_sqrt_of_sq_le (by norm_num)
  have hi : √25.92 ≤ 6 := sqrt_le_iff.2 (by norm_num)
  refine (Engine.D_le (a := 1 / 2 ^ 103) (ρ := 1 / 8) (by linarith) ?_ (by norm_num) ?_ (by norm_num)).trans ?_
  · rw [gaussWeight, neg_div, e]
    exact Engine.exp_neg_le (y := 0) 103 le_rfl (by norm_num) (by norm_num [Engine.T, sum_range_succ, Nat.factorial])
  · rw [neg_div, e]
    exact Engine.exp_neg_le (y := 0) 3 le_rfl (by norm_num) (by norm_num [Engine.T, sum_range_succ, Nat.factorial])
  · refine le_trans ?_ (add_one_le_exp unit)
    calc _ ≤ (1 + 2 * (1 / 2 ^ 103) / (1 - 1 / 8) / (2.5066 * 5)) * (1 + 2 * (60 : ℕ) * (2.5067 * 6) / 256 ^ 16 : ℝ) := by gcongr
      _ ≤ _ := by norm_num [unit]
theorem ratio_mask (i : Fin 28672) : RatioLe (ex ((14 : ℕ) * unit)) (maskChain i) (gauss (maskWidth i)) := by
  unfold maskChain maskWidth
  dsimp only
  split_ifs
  exacts [ratio_chain 2 _ 14 (by decide) (by decide), ratio_chain 4 _ 14 (by decide) (by decide),
    ratio_chain 5 _ 14 (by decide) (by decide), ratio_chain 4 _ 14 (by decide) (by decide)]
theorem ratio_error (g : Group) : RatioLe (ex ((8 : ℕ) * unit)) (errorDraw g) (gauss (errorWidth g)) := by
  unfold errorDraw errorWidth
  split_ifs
  · exact ratio_chain 1 _ 8 (by decide) (by decide)
  · exact (Engine.draw_near _ 60 16 (by positivity)).mono (small_le.trans (exp_le_exp.2 (by push_cast; linarith [unit_pos])))

/-! ## Counts -/
theorem card_place : Nat.card Place ≤ 222784 := by rw [Nat.card_congr places, Nat.card_fin]
theorem card_group : Nat.card Group ≤ 54 := by
  rw [← Nat.card_congr (proxy_equiv% Group)]
  simp [show rowsUnderSk.length = 42 by decide +kernel, show rowsUnderOk.length = 6 by decide +kernel]
theorem card_digit : Nat.card Digit ≤ 248 * 19 := by
  have a : Fintype.card Target = 248 := by
    rw [← Fintype.card_congr (proxy_equiv% Target)]
    simp only [Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
    decide +kernel
  have b : ∀ l, Checks.prime l ≤ 3 ^ 19 := by decide
  have c (t : Target) : Nat.clog 3 t.p ≤ 19 := (Nat.clog_le_iff_le_pow (by norm_num)).2 (by
    cases t
    exacts [b _, show q ≤ _ by decide, b _])
  rw [Nat.card_eq_fintype_card, Fintype.card_sigma, ← a, ← card_univ, ← smul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun t _ => (Fintype.card_fin _).trans_le (c t)

/-! ## All draws -/
theorem gamma_eq : 2 ^ 54 * gammaWidth = width 19 [650 * 2 ^ 43] := mul_div_cancel₀ _ (by positivity)
theorem ratio_draw : RatioLe (ex (2 ^ (-78 : ℝ))) Draw.law Draw.exact := by
  have u (n : ℕ) : 0 ≤ n * unit := mul_nonneg n.cast_nonneg unit_pos.le
  have w := ratio_chain 11 [5018819977] 26 (by decide +kernel) (by decide)
  have h1 := ratio_indep (ι := Place) _ card_place (u _) fun _ => w
  have h2 := ratio_indep 128 (Nat.card_fin _).le (u _) fun _ => ratio_chain 18 [650 * 2 ^ 43] 40 (by decide +kernel) (by decide)
  have h3 := ratio_indep 28672 (Nat.card_fin _).le (u _) ratio_mask
  have h4 := ratio_indep 512 (Nat.card_fin _).le (u _) fun _ => ratio_chain 8 [5764803] 20 (by decide +kernel) (by decide)
  have h5 := ratio_indep 512 (Nat.card_fin _).le (u _) fun _ => ratio_chain 9 [49407927] 22 (by decide +kernel) (by decide)
  have h6 := ratio_indep (ι := Digit) _ card_digit (u _) fun _ => w
  have h7 := ratio_indep _ card_group (mul_nonneg (Nat.cast_nonneg 4) (mul_nonneg (Nat.cast_nonneg 15360) (u 8)))
    fun g => ratio_each (n := 4) (ratio_each (n := 15360) (ratio_error g))
  unfold Draw.law Draw.exact
  rw [gamma_eq]
  refine RatioLe.mono (h1.bind fun _ _ => h2.bind fun _ _ => h3.bind fun _ _ => h4.bind fun _ _ => h5.bind fun _ _ =>
    h6.bind fun _ _ => h7.bind_left _) ?_
  simp only [← ex_add]
  refine ex_mono ?_
  rw [rpow_neg (by norm_num)]
  norm_num [unit]
theorem chain_size (i : ℕ) (named : List ℕ) {v : ℤ} (h : v ∈ (chain i named).support) :
    |v| ≤ 155 * (((List.range' 1 i).map chainWeight ++ named).sum : ℕ) := by
  simpa only [zero_add, Nat.cast_ofNat, Nat.cast_list_sum] using
    Round.fold_size (B := (155 : ℕ)) (fun _ => Round.draw_size) _ (.pure 0) 0 (by simp) v h
theorem mem_law {f : Draw} (h : f ∈ Draw.law.support) : (∀ k, f.noise k ∈ (chain 19 [650 * 2 ^ 43]).support) ∧
    ∀ g a k, f.e g a k ∈ (errorDraw g).support := by
  obtain ⟨_, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain ⟨_, hν, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  iterate 4 obtain ⟨_, -, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain ⟨_, he, h⟩ := (PMF.mem_support_bind_iff ..).1 h
  obtain rfl := (PMF.mem_support_pure_iff ..).1 h
  exact ⟨mem_indep hν, fun g a => mem_each (mem_each (mem_indep he g) a)⟩
theorem rounds (x : Place → ℤ) (f : Draw) (h : ∀ k, |f.noise k| ≤ 59 * 2 ^ 54) :
    Rounds x (f.gamma + nearGamma (autoOf (x - f.mask))) := fun k => by
  have := abs_le.1 (h k)
  simp only [Pi.add_apply, Draw.gamma, nearGamma, autoOf, Pi.sub_apply, mul_sub, mul_assoc, abs_le]
  generalize weight k * f.mask (.auto k) = a, weight k * x (.auto k) = b, f.noise k = ν at *
  omega

/-! ## The rounding -/
/-- One rounded value against a coin and a Gaussian at the centre that the coin moves. -/
theorem ratio_round {sd : ℝ} (hs : 0 < sd) (k : ℕ) (C t : ℤ) :
    RatioLe (ex (Gauss.delta (sd / 2 ^ k))) ((gauss sd).map fun d => roundGrid k C d + t)
      ((roundCoin k).bind fun e => gauss (sd / 2 ^ k) ((C + e) / 2 ^ k + t)) := by
  have s0 : 0 < sd / 2 ^ k := by positivity
  have h : RatioLe (ex (Gauss.delta (sd / 2 ^ k))) (roundedDraw (gauss sd) k C)
      (coined (roundCoin k) fun e => gauss (sd / 2 ^ k) ((C + e) / 2 ^ k)) := fun ⟨e, y⟩ => by
    rw [Round.real_apply, Flood.coined_apply, Round.coin_apply]
    split_ifs
    · rw [Round.exact_mass hs, mul_left_comm]
      exact mul_le_mul_left (ex_mono (by linarith [Round.lg_le s0 ((C + e) / 2 ^ k), Round.lg_zero hs, Engine.delta_eq (sd / 2 ^ k)])) _
    · exact zero_le
  convert h.map fun y => y.2 + t using 1
  · rw [roundedDraw, PMF.map_comp]; rfl
  · rw [coined, PMF.map_bind]
    refine congrArg _ (funext fun e => ?_)
    rw [PMF.map_comp, ← Gauss.gauss_map_add s0.ne']; rfl
theorem le_width (i k : ℕ) : 13.2 * k ≤ width i [k] := by
  have : ∀ ws : List ℕ, 0 ≤ norm2 ws := fun ws => List.sum_nonneg (by simp only [List.forall_mem_map]; intros; positivity)
  refine mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le ?_) (by norm_num)
  exact (le_add_of_nonneg_left (this _)).trans_eq (norm2_snoc _ k).symm
theorem wide_pos : 0 < wide := lt_of_lt_of_le (by norm_num) (le_width 12 _)
theorem three_le : 3 ≤ gammaWidth := (le_div_iff₀ (by positivity)).2 (le_trans (by norm_num) (le_width 19 _))
theorem grid_eq (C d : ℤ) : roundGrid 54 C d = (C + d + 2 ^ 53) / 2 ^ 54 := by
  rw [Round.out_iff, Round.fits_iff]; omega
/-- The opened values are Gaussians at the secrets. -/
theorem opened_eq {s : ℝ} (hs : s ≠ 0) (x : ι → ℤ) :
    (indep fun p => gauss s (x p)) = (gaussVec fun _ => s).map (x - ·) := by
  have (p : ι) : gauss s (x p) = (gauss s).map (x p - ·) := by
    have := congrArg (PMF.map (· + x p)) (Gauss.gauss_map_neg hs 0)
    rw [Gauss.gauss_map_add hs, neg_zero, zero_add, PMF.map_comp] at this
    exact this.symm.trans (congrArg (PMF.map · _) (funext fun a => neg_add_eq_sub a _))
  simp only [this, gaussVec, indep_eq, Subgaussian.pi_map]; rfl
end Samplers
open Samplers

theorem chains : Chains := ⟨ratio_draw, fun P x f hf => ⟨rounds x f fun k =>
    (chain_size _ _ ((mem_law hf).1 k)).trans (by decide +kernel), fun g hg a k => by
  have := (mem_law hf).2 g a k
  rw [errorDraw, if_pos hg] at this
  exact (chain_size _ _ this).trans (by decide)⟩⟩

theorem rounding : Rounding := fun x => by
  have s0 : 0 < 2 ^ 54 * gammaWidth := by linarith [three_le]
  have e : 2 ^ 54 * gammaWidth / 2 ^ 54 = gammaWidth := mul_div_cancel_left₀ _ (by positivity)
  unfold roundedFirst roundedAt
  rw [opened_eq wide_pos.ne']
  refine RatioLe.trans (k' := 1) (RatioLe.bind_right _ fun a _ => ?_) (.of_eq (PMF.bind_map ..).symm le_rfl) |>.mono (mul_one _).le
  have h := ratio_indep 128 (Nat.card_fin _).le (Gauss.delta_nonneg _) fun k =>
    ratio_round s0 54 (2 ^ 30 * weight k * a (.auto k)) (nearGamma (autoOf (x - a)) k)
  have c (k : Fin 128) (y : ℤ) : (((2 ^ 30 * weight k * a (.auto k) : ℤ) : ℝ) + y) / 2 ^ 54 + nearGamma (autoOf (x - a)) k =
      aim x k + (nearGamma (autoOf (x - a)) k - (weight k * (x - a) (.auto k) : ℤ) / 2 ^ 24 + y / 2 ^ 54) := by
    rw [aim, Pi.sub_apply]; push_cast; ring
  simp only [e, c, grid_eq, indep_eq, Subgaussian.pi_map, Subgaussian.pi_bind] at h
  have d : (128 : ℕ) * Gauss.delta gammaWidth ≤ 2 ^ (-200 : ℝ) := by
    have := (Gauss.delta_antitone (by norm_num) three_le).trans Engine.delta_three
    rw [rpow_neg (by norm_num)]
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans (by norm_num)
  convert (h.map (x - a, ·)).mono (ex_mono d) using 1
  · rw [PMF.map_comp, gaussVec, indep_eq]; rfl
  · rw [PMF.map_bind]; simp only [Function.comp_apply, indep_eq]; rfl
end Graupel.Keygen.Whole
