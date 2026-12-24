import Ml87.Glaze.Groups.Proof.Ripple.Moments
import Ml87.Glaze.Groups.Proof.Ripple.Extra
import Ml87.Glaze.Groups.Proof.Ripple.Weighted
-- A copy of `Ml87.Glaze.Joined.Proof.Ripple.Release` for keys on small groups.
/-! # A pass is a rejection step off a rare set of nonces -/
noncomputable section
namespace Glaze.Game.Joined.Rip
open Common hiding Vec
open MeasureTheory ProbabilityTheory Classical JointTest JointTest.Proof Real Glaze.Game.Prem
open Finset hiding image
open scoped ENNReal Matrix
attribute [local irreducible] images
variable {L : Line} {ι : Type} [Fintype ι] {A : Mat} {P : ι → Signs} {ν : ι → Coef → Measure ℝ} {F E : ι → ℝ → Coef → ℝ}

/-- The weights of the ripple: twice the first 128 coefficients, and a bound on the rest. -/
def share (L : Line) (k : ℕ) : ℝ := if k < 128 then 2 * coef L (k + 1) else 2 * 4096
def tone (k : ℕ) : ℝ := freq (min (k + 1) 128 : ℕ)
/-- A bound on the ripple at the nonces `y`, from bounds `G` on the first terms and `E` on the rest. -/
def rippleAt (L : Line) (G E : ι → ℝ → Coef → ℝ) (y : ι → Coef) : ℝ := ∑ k ∈ range 129, share L k * ∏ i, (if k < 128 then G else E) i (tone k) (y i)
theorem share_nonneg (k : ℕ) : 0 ≤ share L k := by unfold share; split_ifs; exacts [mul_nonneg zero_le_two (coef_mem L _).1, by norm_num]
theorem freq_mono {a b : ℕ} (h : a ≤ b) : freq a ≤ freq b := by
  have := log_pos one_lt_two
  unfold freq; gcongr
theorem freq_nonneg (a : ℕ) : 0 ≤ freq a := by have := log_pos one_lt_two; unfold freq; positivity
theorem tone_mem (k : ℕ) : 0 ≤ tone k ∧ tone k ≤ freq 128 := ⟨freq_nonneg _, freq_mono (b := 128) (min_le_right ..)⟩
theorem sum_share (f : ℕ → ℝ → ℝ) : ∑ k ∈ range 129, share L k * f k (tone k) = 2 * ∑ k ∈ range 128, coef L (k + 1) * f k (freq (k + 1)) + 2 * 4096 * f 128 (freq 128) := by
  rw [sum_range_succ, mul_sum]
  refine congrArg₂ (· + ·) (sum_congr rfl fun k hk => ?_) rfl
  rw [mem_range] at hk
  rw [share, if_pos hk, tone, min_eq_left hk, mul_assoc]; rfl
variable (W : ∀ i, Wave L A (P i) (ν i) (F i) (E i))
include W
theorem E_nonneg (i : ι) {φ : ℝ} (h : 0 ≤ φ) (y : Coef) : 0 ≤ E i φ y := ((W i).le φ φ y h le_rfl).1.trans ((W i).le φ φ y h le_rfl).2
theorem ripple_le (y : ι → Coef) : 2 * ∑' k : ℕ, coef L (k + 1) * exp (-freq (k + 1) ^ 2 * r2 / 2) * ∏ i, ‖charFun (ν i (y i)) (freq (k + 1))‖ ≤ rippleAt L F E y := by
  have d1 (k : ℕ) : exp (-freq (k + 1) ^ 2 * r2 / 2) ≤ 1 := exp_le_one_iff.2 (by have := Grid.r2_pos; nlinarith [sq_nonneg (freq (k + 1))])
  have c1 (k : ℕ) : ∏ i, ‖charFun (ν i (y i)) (freq (k + 1))‖ ≤ 1 := prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by haveI := (W i).prob (y i); exact norm_charFun_le_one _
  have n0 (k : ℕ) : 0 ≤ coef L (k + 1) * exp (-freq (k + 1) ^ 2 * r2 / 2) * ∏ i, ‖charFun (ν i (y i)) (freq (k + 1))‖ := by have := (coef_mem L (k + 1)).1; positivity
  have sm : Summable fun k : ℕ => coef L (k + 1) * exp (-freq (k + 1) ^ 2 * r2 / 2) * ∏ i, ‖charFun (ν i (y i)) (freq (k + 1))‖ :=
    .of_nonneg_of_le n0 (fun k => (mul_le_of_le_one_right (by have := (coef_mem L (k + 1)).1; positivity) (c1 k)).trans (mul_le_of_le_one_left (exp_pos _).le (coef_mem L _).2)) dither_sum.1
  have X0 : 0 ≤ ∏ i, E i (freq 128) (y i) := prod_nonneg fun i _ => E_nonneg W i (freq_nonneg 128) _
  rw [rippleAt, sum_share fun k φ => ∏ i, (if k < 128 then F else E) i φ (y i), ← sm.sum_add_tsum_nat_add 128, mul_add, mul_assoc 2, if_neg (lt_irrefl _)]
  refine add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum fun k hk => ?_) zero_le_two) (mul_le_mul_of_nonneg_left ?_ zero_le_two)
  · rw [if_pos (mem_range.1 hk), mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (by positivity) (d1 k)).trans (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (W i).char ..)) (coef_mem L _).1
  · have st := (summable_nat_add_iff 128).2 dither_sum.1
    refine (((summable_nat_add_iff 128).2 sm).tsum_le_tsum (fun k => ?_) (st.mul_right (∏ i, E i (freq 128) (y i)))).trans ?_
    · refine mul_le_mul (mul_le_of_le_one_left (exp_pos _).le (coef_mem L _).2) (prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ((W i).char ..).trans ?_) (by positivity) (exp_pos _).le
      exact ((W i).le _ _ _ (freq_nonneg 128) (freq_mono (a := 128) (b := k + 128 + 1) (by omega))).2
    · rw [tsum_mul_right]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ dither_sum.2) X0
      rw [← dither_sum.1.sum_add_tsum_nat_add 128]
      exact le_add_of_nonneg_left (sum_nonneg fun _ _ => (exp_pos _).le)
theorem rippleAt_le (y : ι → Coef) : rippleAt L F E y ≤ rippleAt L E E y := sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (by
  split_ifs
  exacts [prod_le_prod₀ (fun i _ => ((W i).le _ _ _ (tone_mem k).1 le_rfl).1) fun i _ => ((W i).le _ _ _ (tone_mem k).1 le_rfl).2, le_rfl]) (share_nonneg k)
omit W in
/-- A moment of a product of independent factors, each at most `es x ^ s` for an `x` of at most one. -/
theorem prod_moment (p : ι → Coef → ℝ≥0∞) (c : ι → ℝ≥0∞) {G : ι → Coef → ℝ} (G0 : ∀ i y, 0 ≤ G i y) {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) {s n : ℕ} (hn : n ≤ Fintype.card ι)
    (h : ∀ i, ∑' y, p i y * .ofReal (G i y ^ s) ≤ c i * .ofReal (es * x ^ s)) :
    ∑' y : ι → Coef, (∏ i, p i (y i)) * .ofReal ((∏ i, G i (y i)) ^ s) ≤ (.ofReal es ^ Fintype.card ι * ∏ i, c i) * .ofReal ((x ^ n) ^ s) := by
  have e0 : 0 ≤ es := by unfold es smoothFactor; norm_num
  simp only [← prod_pow, ENNReal.ofReal_prod_of_nonneg fun i _ => pow_nonneg (G0 i _) s, ← prod_mul_distrib]
  rw [Subgaussian.tsum_pi (B := fun _ => Coef) fun i y => p i y * .ofReal (G i y ^ s)]
  refine (prod_le_prod' fun i _ => h i).trans ?_
  rw [prod_mul_distrib, prod_const, card_univ, ENNReal.ofReal_mul e0, mul_pow, mul_left_comm, ← mul_assoc, ← ENNReal.ofReal_pow (p := x ^ s) (by positivity), pow_right_comm]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity) (pow_le_pow_of_le_one x0 x1 hn) s)) _
theorem moment_two (h : L ∈ lines) (hn : L.fewest ≤ Fintype.card ι) (w : ι → Common.Vec 8 Fq) :
    mean (indep fun i => onCoset (images A) (P i) (w i)) (fun y => .ofReal (rippleAt L F E y ^ 2)) ≤ .ofReal es ^ Fintype.card ι * .ofReal ((1.005 * 2 ^ (-40.5 : ℝ)) ^ 2) := by
  let x (k : ℕ) (φ : ℝ) : ℝ := (if k < 128 then front L φ else 1) * exp (-expo L 2 φ)
  have f0 (φ) : 0 < front L φ := by
    have o := (lineFacts h).omega; have : 0 ≤ bee L φ * (2 * omega L - omega L ^ 2) := mul_nonneg (sq_nonneg _) (by nlinarith [o.1, o.2])
    unfold front; positivity
  have x0 (k φ) : 0 < x k φ := mul_pos (by split_ifs; exacts [f0 φ, one_pos]) (exp_pos _)
  have x1 (k φ) : x k φ ≤ 1 := mul_le_one₀ (by split_ifs; exacts [(front_mem h φ).2, le_rfl]) (exp_pos _).le (exp_le_one_iff.2 (neg_nonpos.2 (expo_nonneg h le_rfl φ)))
  have G0 (k i y) : 0 ≤ (if k < 128 then F else E) i (tone k) y := by split_ifs; exacts [((W i).le _ _ _ (tone_mem k).1 le_rfl).1, E_nonneg W i (tone_mem k).1 y]
  have T : ∑ k ∈ range 129, share L k * x k (tone k) ^ L.fewest ≤ 1.005 * 2 ^ (-40.5 : ℝ) := by
    rw [sum_share fun k φ => x k φ ^ L.fewest]
    refine le_of_eq_of_le ?_ (second h)
    simp only [x, if_neg (lt_irrefl 128), one_mul]
    exact congrArg (2 * · + _) (sum_congr rfl fun k hk => by rw [if_pos (mem_range.1 hk)])
  have T0 : 0 < ∑ k ∈ range 129, share L k * x k (tone k) ^ L.fewest :=
    sum_pos' (fun k _ => mul_nonneg (share_nonneg k) (pow_pos (x0 ..) _).le) ⟨128, by simp, mul_pos (by norm_num [share]) (pow_pos (x0 ..) _)⟩
  simp only [mean, indep_apply]
  refine (sum_moment _ _ 2 (fun k _ => share_nonneg k) (fun k _ => pow_pos (x0 k (tone k)) L.fewest) (fun k _ y => prod_nonneg fun i _ => G0 k i _) T0 fun k _ =>
    prod_moment _ (fun _ => 1) (G0 k) (x0 ..).le (x1 ..) hn fun i => ?_).trans ?_
  · rw [one_mul]
    simp only [x]
    split_ifs
    exacts [((W i).two _ _ (tone_mem k).1 (tone_mem k).2).1, by rw [one_mul]; exact ((W i).two _ _ (tone_mem k).1 (tone_mem k).2).2]
  · rw [prod_const_one, mul_one]; gcongr
/-- The set `ℬ` is rare under all weights whose sixteenth moments are small. -/
theorem rare_le (h : L ∈ lines) (hn : L.fewest ≤ Fintype.card ι) (p : ι → Coef → ℝ≥0∞) (c : ι → ℝ≥0∞)
    (hp : ∀ i φ, 0 ≤ φ → φ ≤ freq 128 → ∑' y, p i y * .ofReal (E i φ y ^ 16) ≤ c i * .ofReal (es * exp (-expo L (16 * (1 + L.t)) φ) ^ 16)) :
    ∑' y : ι → Coef, (∏ i, p i (y i)) * ind (2⁻¹ ^ 22 < rippleAt L E E y) ≤ (.ofReal es ^ Fintype.card ι * ∏ i, c i) * .ofReal (2⁻¹ ^ 196) := by
  let x (φ : ℝ) : ℝ := exp (-expo L (16 * (1 + L.t)) φ)
  have x1 (φ) : x φ ≤ 1 := exp_le_one_iff.2 (neg_nonpos.2 (expo_nonneg h (by linarith [(lineFacts h).t.1]) φ))
  have T : ∑ k ∈ range 129, share L k * x (tone k) ^ L.fewest ≤ 2 ^ (-34.3 : ℝ) := (sum_share fun _ φ => x φ ^ L.fewest).trans_le (sixteenth h)
  have T0 : 0 < ∑ k ∈ range 129, share L k * x (tone k) ^ L.fewest :=
    sum_pos' (fun k _ => mul_nonneg (share_nonneg k) (by positivity)) ⟨128, by simp, mul_pos (by norm_num [share]) (by positivity)⟩
  have m := sum_moment (fun y : ι → Coef => ∏ i, p i (y i)) _ (G := fun k y => ∏ i, E i (tone k) (y i)) 16 (fun k _ => share_nonneg k) (fun k _ => pow_pos (exp_pos _) L.fewest)
    (fun k _ y => prod_nonneg fun i _ => E_nonneg W i (tone_mem k).1 _) T0 fun k _ =>
      prod_moment p c (fun i => E_nonneg W i (tone_mem k).1) (exp_pos _).le (x1 _) hn fun i => hp i _ (tone_mem k).1 (tone_mem k).2
  refine le_trans ?_ ((mul_le_mul_right m (.ofReal ((2 ^ 22) ^ 16))).trans ?_)
  · rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun y => ?_
    rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_right ?_ _
    by_cases c : 2⁻¹ ^ 22 < rippleAt L E E y
    · rw [ind_pos c]
      simp only [rippleAt, ite_self] at c
      refine ENNReal.one_le_ofReal.2 (le_trans (by rw [← mul_pow]; norm_num) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) c.le 16) (by positivity)))
    · rw [ind_neg c]; exact zero_le
  · rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ T0.le T 16) (by positivity)).trans ?_)) _
    rw [← rpow_natCast (2 ^ (-34.3 : ℝ)), ← rpow_mul two_pos.le]
    exact (mul_le_mul_of_nonneg_left (show _ ≤ (2⁻¹ : ℝ) ^ 548 by simpa using Glaze.Proof.two_rpow_le (x := 34.3 * (16 : ℕ)) 548 (by norm_num)) (by positivity)).trans_eq
      (by rw [show (2⁻¹ : ℝ) ^ 548 = (2⁻¹ ^ 22) ^ 16 * 2⁻¹ ^ 196 by rw [← pow_mul, ← pow_add], ← mul_assoc, ← mul_pow]; norm_num)

/-- The uncut masses are the weights of `𝒬` times the comb. -/
theorem uncut_near [Nonempty ι] (s : ∀ i, Signer L A (P i)) (h : Fintype.card ι ≤ 128) (w : ι → Common.Vec 8 Fq) (good : ∀ i, Inside (w i)) (v : ℤ) : ∃ K : ℝ,
    0.9999 * (Prem.kept A)⁻¹ ^ Fintype.card ι * (unit * exp (-(v * unit))) ≤ K ∧ ∀ y, ∃ e, -1 ≤ e ∧ |e| ≤ rippleAt L F E y ∧
      Within (.ofReal (1 + 2⁻¹ ^ 80)) (onImages A w (fun y => terms L Set.univ (sumMass fun i => massOf L.t A (P i) (spherical (chiLaw 257)) (y i)) v) y)
        (.ofReal (K * (1 + e)) * indep (fun i => onCoset (images A) (P i) (w i)) y) := by
  have η1 : (2⁻¹ : ℝ) ^ 110 < 1 := by norm_num
  choose N N1 N2 N3 using fun i => (Proof.cosetMass _ _ _ (images A) _ (P i) η1 (s i).honest).2 (w i)
  have sh : 0 < (images A).share := (s (Classical.arbitrary ι)).honest.2.2.1
  have G := size_pos' A
  have N0 (i) : 0 < N i := lt_of_lt_of_le (by have := sub_pos.2 η1; positivity) (N1 i)
  have u0 := Grid.unit_mem.1
  have C0 := (lev_mem L).1
  refine ⟨unit * lev L * exp (Fintype.card ι * unit ^ 2 / 24 - v * unit) * ∏ i, (N i / ((images A).share * Prem.kept A)), ?_, fun y => ?_⟩
  · have a : ((1 - 2⁻¹ ^ 110) * (Prem.kept A)⁻¹) ^ Fintype.card ι ≤ ∏ i, (N i / ((images A).share * Prem.kept A)) := by
      rw [← card_univ, ← prod_const]
      refine prod_le_prod₀ (fun _ _ => by have := sub_pos.2 η1; positivity) fun i _ => ?_
      rw [le_div_iff₀ (by positivity)]
      refine le_trans (le_of_eq ?_) (N1 i); field_simp
    have b : 0.99999 ≤ (1 - 2⁻¹ ^ 110 : ℝ) ^ Fintype.card ι := by
      have := one_add_mul_le_pow (a := -(2⁻¹ ^ 110 : ℝ)) (by norm_num) (Fintype.card ι)
      have n' : (Fintype.card ι : ℝ) ≤ 128 := by exact_mod_cast h
      rw [← sub_eq_add_neg] at this
      refine le_trans ?_ this
      have : (Fintype.card ι : ℝ) * 2⁻¹ ^ 110 ≤ 128 * 2⁻¹ ^ 110 := by gcongr
      norm_num at this ⊢; linarith
    have c : exp (-(v * unit)) ≤ exp (Fintype.card ι * unit ^ 2 / 24 - v * unit) :=
      exp_le_exp.2 (by have : 0 ≤ Fintype.card ι * unit ^ 2 / 24 := by positivity
                       linarith)
    rw [mul_pow] at a
    calc 0.9999 * (Prem.kept A)⁻¹ ^ Fintype.card ι * (unit * exp (-(v * unit)))
        ≤ unit * 0.99999 * exp (-(v * unit)) * (0.99999 * (Prem.kept A)⁻¹ ^ Fintype.card ι) := by
          have : 0 ≤ (Prem.kept A)⁻¹ ^ Fintype.card ι * (unit * exp (-(v * unit))) := by positivity
          nlinarith
      _ ≤ _ := by gcongr; exact le_trans (by gcongr) a
  haveI := fun i => (W i).prob (y i)
  obtain ⟨e, e0, he, c⟩ := comb_laws L (fun i => ν i (y i)) v
  refine ⟨e, e0, he.trans (ripple_le W y), ?_⟩
  unfold onImages
  rw [indep_apply]
  split_ifs with on
  swap
  · obtain ⟨i, hi⟩ := not_forall.1 on
    rw [prod_eq_zero (f := fun i => onCoset (images A) (P i) (w i) (y i)) (mem_univ i) ((N3 i _).trans (if_neg (by rwa [images_image]))), mul_zero]
    exact ⟨zero_le, zero_le⟩
  let a (i : ι) : ℝ := JointTest.normal (P i).cov (fun j => y i j + (P i).shift j) / ((images A).share * Prem.kept A)
  have a0 (i) : 0 ≤ a i := div_nonneg (normal_nonneg _ _) (by positivity)
  have m (i n) := (W i).mass (y i) n (on i ▸ good i)
  have t1 : Within (.ofReal (1 + 2⁻¹ ^ 108) ^ Fintype.card ι) (terms L Set.univ (sumMass fun i => massOf L.t A (P i) (spherical (chiLaw 257)) (y i)) v)
      ((∏ i, .ofReal (a i)) * terms L Set.univ (sumMass fun i => untilted (ν i (y i))) v) := by
    rw [← terms_mul]
    simp only [← sumMass_mul]
    exact ⟨terms_le (fun n => (Within.sumMass m n).1) v, terms_le (fun n => (Within.sumMass m n).2) v⟩
  have e1 : 0 ≤ 1 + e := by linarith
  have same : (∏ i, ENNReal.ofReal (a i)) * .ofReal (unit * lev L * exp (Fintype.card ι * unit ^ 2 / 24 - v * unit) * (1 + e)) =
      .ofReal (unit * lev L * exp (Fintype.card ι * unit ^ 2 / 24 - v * unit) * (∏ i, (N i / ((images A).share * Prem.kept A))) * (1 + e)) *
        ∏ i, onCoset (images A) (P i) (w i) (y i) := by
    have q (i) : onCoset (images A) (P i) (w i) (y i) = .ofReal (JointTest.normal (P i).cov (fun j => y i j + (P i).shift j) / N i) := by
      rw [N3, if_pos (by rw [images_image, on])]
    have p1 : 0 ≤ ∏ i, a i := prod_nonneg fun i _ => a0 i
    have p2 : 0 ≤ ∏ i, (N i / ((images A).share * Prem.kept A)) := prod_nonneg fun i _ => by have := N0 i; positivity
    have l0 : 0 ≤ lev L := by linarith
    simp only [q]
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => a0 i, ← ENNReal.ofReal_prod_of_nonneg fun i _ => div_nonneg (normal_nonneg ..) (N0 i).le, ← ENNReal.ofReal_mul p1,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have : (∏ i, (N i / ((images A).share * Prem.kept A))) * ∏ i, (JointTest.normal (P i).cov (fun j => y i j + (P i).shift j) / N i) = ∏ i, a i := by
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun i _ => by have := N0 i; simp only [a]; field_simp
    linear_combination (-(unit * lev L * exp (Fintype.card ι * unit ^ 2 / 24 - v * unit) * (1 + e))) * this
  rw [← same]
  refine (t1.trans ((Within.refl _).mul c)).mono ?_
  rw [one_mul, pow_mul, ← mul_pow, Grid.factor_eq, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (by positivity) (show _ ≤ 1 + (2⁻¹ : ℝ) ^ 100 by norm_num) _).trans ((pow_le_small (by positivity) (by norm_num) h).trans ?_))
  have n' : (Fintype.card ι : ℝ) ≤ 128 := by exact_mod_cast h
  have : 1.001 * (Fintype.card ι : ℝ) * 2⁻¹ ^ 100 ≤ 1.001 * 128 * 2⁻¹ ^ 100 := by gcongr
  norm_num at this ⊢; linarith

end Glaze.Game.Joined.Rip
