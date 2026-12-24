import MoulinMajority.Live.Hints.Proof.TransferBells
import Common.Ladder.Proof.Ring
import Common.Tools.Ring
/-! # One challenge: from the dither to normal vectors -/
noncomputable section
namespace MoulinMajority.Live.Hints
open Common Finset Moulin.Proof Moulin.Proof.Chain Moulin.Proof.Chain.Dither Classical MeasureTheory
open Moulin (Fp)
open Moulin.Rejection (noise real)
open Shared.Gauss.Numbers (dens)
open scoped ENNReal

theorem gauss_tight {d lift floor} (h : Fit d lift floor) (z : ℤ) :
    gauss (IdealSigner.dev d) 0 z ≤ 1 * (Moulin.P : ℝ≥0∞)⁻¹ * .ofReal (dens (width d) (z / Moulin.P)) := by
  have P : (0 : ℝ) < Moulin.P := by norm_num
  have s : 0 < IdealSigner.dev d := (div_pos_iff_of_pos_right P).1 h.width_pos
  refine (gauss_le s z).trans_eq ?_
  rw [one_mul, dens_scale s P, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos P, ENNReal.ofReal_natCast]; rfl
theorem plain_le (x : Pair) (a : Both Fp) (d : Pair) : plain d ≤ unif (Both Fp) (residues row x a d) *
    bells (width row.d1) (width row.d2) (centre row (blank x a (residues row x a d))) (Dither.rounded row x a d) := by
  have key : plain d ≤ 1 ^ (5 * 256 + 6 * 256) * (unif (Both Fp) (residues row x a d) *
      Dither.normal (width row.d1) (width row.d2) (centre row (blank x a (residues row x a d))) (Dither.rounded row x a d)) := by
    rw [plain, IdealSigner.normal, Shared.Gauss.Numbers.pair_apply, each_apply, each_apply, unif_pair, Dither.normal, ← regroup]
    have one {n : ℕ} {f g : Fin n → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ k, f k ≤ c * g k) : ∏ k, f k ≤ c ^ n * ∏ k, g k :=
      (Finset.prod_le_prod' fun k _ => h k).trans_eq (by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin])
    exact mul_le_mul' (one fun k => (gauss_tight (fits .c32).1 _).trans_eq (congrArg (fun t => _ * ENNReal.ofReal (dens _ t)) (top_centre ..).symm))
      (one fun k => (gauss_tight (fits .c32).2 _).trans_eq (congrArg (fun t => _ * ENNReal.ofReal (dens _ t)) (top_centre ..).symm))
  rwa [one_pow, one_mul] at key
theorem lifted_eq (a : Both Fp) (m x d : Pair) :
    lifted a m x d = (modq (Dither.rounded row x a d).1 + modq m.1, modq (Dither.rounded row x a d).2 + modq m.2) := by
  have h := modq_back row (blank x a (residues row x a d)) (Dither.rounded row x a d)
  rw [back_rounded] at h
  simp only [lifted, h.1, h.2]
/-- The weight of F on the lifted nonce, under normal densities. -/
def smeared (a : Both Fp) (m x : Pair) (F : Both Fq → ℝ≥0∞) : ℝ≥0∞ := mean (unif (Both Fp)) fun e =>
  ∑' Y : Pair, bells (width row.d1) (width row.d2) (centre row (blank x a e)) Y * F (modq Y.1 + modq m.1, modq Y.2 + modq m.2)
theorem plain_spread (a : Both Fp) (m x : Pair) (F : Both Fq → ℝ≥0∞) : mean plain (fun d => F (lifted a m x d)) ≤ smeared a m x F := by
  let H (p : Both Fp × Pair) : ℝ≥0∞ := unif (Both Fp) p.1 *
    (bells (width row.d1) (width row.d2) (centre row (blank x a p.1)) p.2 * F (modq p.2.1 + modq m.1, modq p.2.2 + modq m.2))
  calc _ ≤ ∑' d, H (residues row x a d, Dither.rounded row x a d) := ENNReal.tsum_le_tsum fun d => by
        simp only [H, lifted_eq, ← mul_assoc]
        exact mul_le_mul_left (plain_le x a d) _
    _ ≤ ∑' p, H p := ENNReal.tsum_comp_le_tsum_of_injective (pair_injective _ x a) H
    _ = _ := by
        rw [ENNReal.tsum_prod']
        simp only [H, ENNReal.tsum_mul_left]
        rw [smeared, mean]
theorem spread_le (a : Both Fp) (m x : Pair) (S : Both Fq → Prop) :
    smeared a m x (fun y => ind (S y)) ≤ mean plain (fun d => ind (S (lifted a m x d))) + .ofReal (1 / 2 ^ 100) := by
  have all : smeared a m x (fun y => ind (S y)) + smeared a m x (fun y => ind ¬ S y) ≤ most := by
    rw [smeared, smeared, ← mean_add]
    refine mean_le _ fun e _ => ?_
    rw [← ENNReal.tsum_add]
    simp only [← mul_add, ind_add_ind_not, mul_one]
    exact bells_sum four_le.2.1.1 four_le.2.1.2 _
  have one := mean_ind_add_not plain fun d => S (lifted a m x d)
  have fail := plain_spread a m x fun y => ind ¬ S y
  refine (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).1 ?_
  calc _ = smeared a m x (fun y => ind (S y)) + (mean plain (fun d => ind (S (lifted a m x d))) + mean plain fun d => ind ¬ S (lifted a m x d)) := by rw [one]
    _ ≤ mean plain (fun d => ind (S (lifted a m x d))) + most := by
        rw [add_left_comm]; exact add_le_add le_rfl ((add_le_add le_rfl fail).trans all)
    _ = _ := by rw [most, ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one, add_assoc, add_comm 1]

/-- The weight of F on z, given the shown vector u. -/
def given (a : Both Fp) (m : Pair) (F : Pair → ℝ≥0∞) (u : Reals) : ℝ≥0∞ := mean (unif (Both Fp)) fun e =>
  ∑' z, bells (rest row.d1 row.lift1) (rest row.d2 row.lift2) (middle a m e + stretch u) z * F z
theorem measurable_inner (μ : Reals) (F : Pair → ℝ≥0∞) (a b : ℝ) : Measurable fun u => ∑' z, bells a b (μ + stretch u) z * F z :=
  Measurable.tsum fun z => (measurable_bells a b μ z).mul_const _
theorem measurable_given (a m F) : Measurable (given a m F) :=
  Measurable.tsum fun _ => (measurable_inner ..).const_mul _
theorem given_le (a m) {F : Pair → ℝ≥0∞} (h : ∀ z, F z ≤ 1) (u) : given a m F u ≤ most := mean_le _ fun _ _ =>
  (ENNReal.tsum_le_tsum fun z => mul_le_of_le_one_right' (h z)).trans (bells_sum four_le.1.1 four_le.1.2 _)
theorem given_conv {B S T : ℝ} (hB : 0 < B) (hS : 0 < S) (hT : 0 < T)
    (e₁ : S ^ 2 = (lam row.lift1 * B) ^ 2 + rest row.d1 row.lift1 ^ 2) (e₂ : T ^ 2 = (lam row.lift2 * B) ^ 2 + rest row.d2 row.lift2 ^ 2)
    (a m F) (v : Reals) : ∫⁻ u, given a m F (v + u) ∂(Common.normal 5 B).prod (Common.normal 6 B) =
      mean (unif (Both Fp)) fun e => ∑' z, bells S T (middle a m e + stretch v) z * F z := by
  simp only [given, mean, stretch_add, ← add_assoc]
  rw [lintegral_tsum fun e => ((measurable_inner ..).const_mul _).aemeasurable]
  refine tsum_congr fun e => ?_
  rw [lintegral_const_mul _ (measurable_inner ..), lintegral_tsum fun z => ((measurable_bells ..).mul_const _).aemeasurable]
  refine congrArg _ (tsum_congr fun z => ?_)
  rw [lintegral_mul_const _ (measurable_bells ..), conv_bells hB (fits .c32).1.rest_pos (fits .c32).2.rest_pos hS hT e₁ e₂]
theorem var_eq : (Moulin.variance : ℝ) = 472433829120 := by norm_num [Moulin.variance]
theorem wide_sq {d lift floor} (h : Fit d lift floor) : wide d lift ^ 2 = (lam lift * √(Moulin.variance * (161 / 160))) ^ 2 + rest d lift ^ 2 := by
  have := h.split
  rw [gain, mul_pow, Real.sq_sqrt (by norm_num)] at this
  rw [wide, Real.sq_sqrt (by positivity), mul_pow (lam lift), Real.sq_sqrt (by positivity), this, var_eq, lam]; ring
theorem given_full (a m F) : ∫⁻ u, given a m F u ∂full = mean (unif (Both Fp)) fun e => ideal (middle a m e) F := by
  have := given_conv (B := √(Moulin.variance * (161 / 160))) (S := s₁) (T := s₂) (Real.sqrt_pos.2 (by rw [var_eq]; norm_num))
    (by linarith [four_le.2.2.1]) (by linarith [four_le.2.2.2]) (wide_sq (fits .c32).1) (wide_sq (fits .c32).2) a m F 0
  have z : stretch 0 = 0 := by simp [stretch]
  simp only [zero_add, z, add_zero] at this
  exact this
theorem moved_centre {g lift : ℕ} (h : 2 * g * q * lift + 1 = Moulin.P) (x m v y : ℤ) (w e : ℤ) :
    ((y + m + v : ℤ) : ℝ) - ((m + (q * w + e : ℤ) / Moulin.P) + lam lift * (x + (1 - 1 / (Moulin.P : ℝ))⁻¹ * (2 * g * v : ℤ))) =
      y - (q * (lift * x + w) + e : ℤ) / Moulin.P := by
  have hP : (Moulin.P : ℝ) ≠ 0 := by norm_num
  have h' : (2 * g * q * lift + 1 : ℝ) = Moulin.P := by exact_mod_cast h
  have h1 : (Moulin.P : ℝ) - 1 ≠ 0 := by norm_num
  have : lam lift * ((1 - 1 / (Moulin.P : ℝ))⁻¹ * (2 * g)) = 1 := by
    rw [lam]; field_simp; linarith
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
  rw [mul_add (lam lift), ← mul_assoc (1 - 1 / (Moulin.P : ℝ))⁻¹, ← mul_assoc (lam lift), this, lam]
  field_simp; ring
theorem given_noise (a : Both Fp) (m x s : Pair) (c : Fin 256 → ℤ) (S : Both Fq → Prop) :
    ∫⁻ ε, given a m (fun z => ind (S (nonceOf s c z))) (real x + (1 - 1 / (Moulin.P : ℝ))⁻¹ • real (Moulin.shift .small c s) + ε) ∂noise =
      smeared a m x fun y => ind (S y) := by
  have g (lift : ℕ) : gain lift = lam lift * √(Moulin.variance / 160) := by rw [var_eq]; rfl
  rw [noise, given_conv (S := width row.d1) (T := width row.d2) (Real.sqrt_pos.2 (by rw [var_eq]; norm_num)) (fits .c32).1.width_pos
    (fits .c32).2.width_pos (by rw [← g]; exact (fits .c32).1.split) (by rw [← g]; exact (fits .c32).2.split)]
  refine mean_congr _ fun e _ => ?_
  let v : Pair := (scale c s.1, scale c s.2)
  rw [← (Equiv.addRight (m + v)).tsum_eq]
  refine tsum_congr fun Y => congrArg₂ _ ?_ ?_
  · rw [bells, bells]
    refine congrArg₂ (· * ·) (prod_congr rfl fun k _ => congrArg _ ?_) (prod_congr rfl fun k _ => congrArg _ ?_)
    · have := moved_centre (g := 5) (lift := row.lift1) (by decide +kernel) (x.1 k) (m.1 k) (v.1 k) (Y.1 k) (-(row.lift1 * a.1 k)).val (e.1 k).valMinAbs
      rw [add_assoc] at this
      exact this
    · have := moved_centre (g := 20) (lift := row.lift2) (by decide +kernel) (x.2 k) (m.2 k) (v.2 k) (Y.2 k) (-(row.lift2 * a.2 k)).val (e.2 k).valMinAbs
      rw [add_assoc] at this
      exact this
  · simp only [nonceOf, Equiv.coe_addRight, Prod.fst_add, Prod.snd_add, v, Ladder.modq_add, modq_scale, ← add_assoc, add_sub_cancel_right]

theorem core_of (N : NormalNonce) (R : RejectStep) : Core := fun s hs c j a m S => by
  let F (z : Pair) : ℝ≥0∞ := ind (S (nonceOf s c.1 z))
  have m0 : most ≠ 0 := by rw [most]; exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have m1 : most ≠ ⊤ := ENNReal.ofReal_ne_top
  have mi : most⁻¹ ≤ 1 := ENNReal.inv_le_one.2 (ENNReal.one_le_ofReal.2 (by norm_num))
  let H (u : Reals) : ℝ≥0∞ := most⁻¹ * given a m F u
  have mH : Measurable H := (measurable_given a m F).const_mul _
  have H1 (u) : H u ≤ 1 := (mul_le_mul_right (given_le a m (fun _ => ind_le_one _) u) _).trans_eq (ENNReal.inv_mul_cancel m0 m1)
  have n := N j H mH H1
  have r := R s hs c j H mH H1
  rw [lintegral_const_mul _ (measurable_given a m F), given_full] at n
  set I := mean (unif (Both Fp)) fun e => ideal (middle a m e) F
  set T := mean (unif Moulin.Block) fun β => mean (unif (Moulin.Coin × Fp)) (fun u => ind (Passed s c.1 j β u)) *
    mean plain fun d => ind (S (lifted a m (β.nonce j) d))
  have acc : mean (unif Moulin.Block) (fun β => mean (unif (Moulin.Coin × Fp)) (fun u => ind (Passed s c.1 j β u)) *
      shown β j ((1 - 1 / (Moulin.P : ℝ))⁻¹ • real (Moulin.shift .small c.1 s)) H) ≤ T + .ofReal (1 / 2 ^ 100) := by
    rw [← mean_add_const]
    refine mean_mono _ fun β _ => ?_
    have : shown β j ((1 - 1 / (Moulin.P : ℝ))⁻¹ • real (Moulin.shift .small c.1 s)) H ≤
        mean plain (fun d => ind (S (lifted a m (β.nonce j) d))) + .ofReal (1 / 2 ^ 100) := by
      refine le_trans ?_ (spread_le a m _ S)
      rw [← given_noise a m _ s c.1 S]
      exact lintegral_mono fun ε => mul_le_of_le_one_left' mi
    refine (mul_le_mul_right this _).trans ?_
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_of_le_one_left' (mean_ind_le_one ..))
  have k : ENNReal.ofReal 0.586 ≤ .ofReal 0.587 * (.ofReal 0.999 * most⁻¹) := by
    rw [most, ← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  calc _ ≤ .ofReal 0.587 * (.ofReal 0.999 * (most⁻¹ * I)) := by
        rw [← mul_assoc (ENNReal.ofReal 0.999), ← mul_assoc]; exact mul_le_mul_left k _
    _ ≤ .ofReal 0.587 * (mean (unif Moulin.Block) (fun β => shown β j 0 H) + .ofReal (1 / 2 ^ 56)) := mul_le_mul_right n _
    _ ≤ (T + .ofReal (1 / 2 ^ 100) + .ofReal (1 / 2 ^ 60)) + 1 * .ofReal (1 / 2 ^ 56) := by
        rw [mul_add]
        exact add_le_add (r.trans (add_le_add acc le_rfl)) (mul_le_mul_left (ENNReal.ofReal_le_one.2 (by norm_num)) _)
    _ ≤ _ := by
        rw [one_mul, add_assoc, add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal (by norm_num))
end MoulinMajority.Live.Hints
