import Flurry.Statement.Vectors
import Common.Smoothing.Proof.Image
import Common.Tools.GaussShift
import Common.HintMlwe.Proof.Sample
/-! # The image of a wide Gaussian pair, in the mean square

Two draws have one image when their difference lies in the kernel. The difference is nearly a Gaussian that is √2 times as
wide, so the chance of a collision is a sum over the kernel at that width, which the dual sum bounds. -/
noncomputable section
open Common
namespace Flurry.Pool
open Classical Finset Function Real Smoothing
open scoped ENNReal
set_option exponentiation.threshold 600

theorem collide {G H : Type} [AddCommGroup G] [AddCommGroup H] (P : PMF G) (φ : G → H) (hφ : ∀ x y, φ (x + y) = φ x + φ y) :
    ∑' t, P.map φ t * P.map φ t = ∑' x, ind (φ x = 0) * mean P fun y => P (y + x) := by
  have e (y : G) : P.map φ (φ y) = ∑' x, ind (φ x = 0) * P (y + x) := by
    rw [← mean_ind_eq, mean_map, mean, ← (Equiv.addLeft y).tsum_eq]
    exact tsum_congr fun x => by rw [mul_comm, Equiv.coe_addLeft, hφ]; exact congrArg (· * _) (ind_congr add_eq_left)
  show mean (P.map φ) (P.map φ) = _
  rw [mean_map]
  simp only [e, mean, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun x => tsum_congr fun y => mul_left_comm ..
/-- The factor for one coordinate. -/
def band : ℝ := (1 + Gauss.delta 100) / (1 - Gauss.delta 100) ^ 2
theorem delta_small : Gauss.delta 100 ≤ 1 / 2 ^ 500 := by
  have h1 := Gauss.pi_sq_gt
  have h2 := Real.log_two_lt_d9
  have := Gauss.delta_le_rpow (s := 100) (k := (500 : ℕ)) (by norm_num) (by nlinarith) (by push_cast; nlinarith)
  rwa [rpow_neg two_pos.le, rpow_natCast, ← one_div] at this
theorem rest_pos : 0 < 1 - Gauss.delta 100 := sub_pos.2 (Gauss.delta_lt_one (by norm_num))
theorem band_pos : 0 < band := div_pos (by linarith [Gauss.delta_nonneg 100]) (pow_pos rest_pos 2)
theorem shifted {s : ℝ} (hs : 200 ≤ s) (x : ℤ) :
    mean (gauss s) (fun z => gauss s 0 (z + x)) ≤ .ofReal (band * density (√2 * s) (x - 0)) := by
  have s0 : 0 < s := by linarith
  have r2 : √2 * √2 = 2 := mul_self_sqrt two_pos.le
  have r1 : 1 ≤ √2 := one_le_sqrt.2 one_le_two
  have r3 : √2 ≤ 2 := by nlinarith
  have t0 := Gauss.theta_pos s0 0
  have k : 0 < √(2 * π) := by positivity
  have lo := (Gauss.theta_mem (a := 100) (s := s) (by norm_num) (by linarith) 0).1
  have hi := (Gauss.theta_mem (a := 100) (s := s / √2) (by norm_num)
    (by rw [le_div_iff₀ (by positivity)]; nlinarith) (-x / 2)).2
  have d1 := rest_pos
  have d0 := Gauss.delta_nonneg 100
  have one (z : ℤ) : gauss s 0 z * gauss s 0 (z + x) = .ofReal (Gauss.rho (√2 * s) x / Gauss.theta s 0 ^ 2) *
      .ofReal (rexp (-((z : ℝ) - -x / 2) ^ 2 / (2 * (s / √2) ^ 2))) := by
    rw [Gauss.gauss_apply s0.ne', Gauss.gauss_apply s0.ne', ← ENNReal.ofReal_mul (div_pos (Gauss.rho_pos ..) t0).le,
      ← ENNReal.ofReal_mul (div_pos (Gauss.rho_pos ..) (pow_pos t0 2)).le, div_mul_div_comm, div_mul_eq_mul_div, sq (Gauss.theta s 0)]
    congr 2
    unfold Gauss.rho
    rw [← exp_add, ← exp_add, mul_pow, div_pow, sq_sqrt two_pos.le]
    congr 1
    push_cast; field_simp; ring
  simp only [mean, one]
  rw [ENNReal.tsum_mul_left, Gauss.tsum_weights (by positivity),
    ← ENNReal.ofReal_mul (div_pos (Gauss.rho_pos ..) (pow_pos t0 2)).le]
  refine ENNReal.ofReal_le_ofReal ?_
  calc _ ≤ Gauss.rho (√2 * s) x / (s * √(2 * π) * (1 - Gauss.delta 100)) ^ 2 * (s / √2 * √(2 * π) * (1 + Gauss.delta 100)) := by
        have := Gauss.rho_pos (√2 * s) x
        have := Gauss.theta_nonneg (s / √2) (-x / 2)
        gcongr
    _ = _ := by rw [band, density, Gauss.rho, sub_zero]; field_simp
theorem density_nonneg {s : ℝ} (hs : 0 ≤ s) (t : ℝ) : 0 ≤ density s t := by unfold density; positivity
theorem summable_density {s : ℝ} (hs : 0 < s) : Summable fun n : ℤ => density s (n - 0) := by
  simpa only [density_eq_N hs] using summable_N (pow_pos hs 2) 0
theorem summable_pair {m n : ℕ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : Summable fun x : (Fin m → ℤ) × (Fin n → ℤ) =>
    (∏ i, density a (x.1 i - 0)) * ∏ i, density b (x.2 i - 0) :=
  Summable.mul_of_nonneg (f := fun x : Fin m → ℤ => ∏ i, density a (x i - 0)) (g := fun x : Fin n → ℤ => ∏ i, density b (x i - 0))
    (summable_pi_prod (g := fun _ n => density a (n - 0)) (fun _ _ => density_nonneg ha.le _) fun _ => summable_density ha)
    (summable_pi_prod (g := fun _ n => density b (n - 0)) (fun _ _ => density_nonneg hb.le _) fun _ => summable_density hb)
    (fun _ => prod_nonneg fun _ _ => density_nonneg ha.le _) fun _ => prod_nonneg fun _ _ => density_nonneg hb.le _
variable {s1 s2 : ℝ} (h1 : 200 ≤ s1) (h2 : 200 ≤ s2) (A : Common.Mat)
include h1 h2
theorem collide_le : ∑' t, (gauss₂ s1 s2).map (image A) t * (gauss₂ s1 s2).map (image A) t ≤
    .ofReal (band ^ 2816 * cosetMass A (fun _ => √2 * s1, fun _ => √2 * s2) 0 0) := by
  have p1 : 0 < √2 * s1 := by positivity
  have p2 : 0 < √2 * s2 := by positivity
  let f (x : Pair) : ℝ := (∏ i, density (√2 * s1) (x.1 i - 0)) * ∏ i, density (√2 * s2) (x.2 i - 0)
  have n1 (x : Vec 5 ℤ) : 0 ≤ ∏ i, density (√2 * s1) (x i - 0) := prod_nonneg fun _ _ => density_nonneg p1.le _
  have n2 (x : Vec 6 ℤ) : 0 ≤ ∏ i, density (√2 * s2) (x i - 0) := prod_nonneg fun _ _ => density_nonneg p2.le _
  have f0 (x) : 0 ≤ f x := mul_nonneg (n1 _) (n2 _)
  have sm : Summable f := summable_pair p1 p2
  have inner (x : Pair) : mean (gauss₂ s1 s2) (fun y => gauss₂ s1 s2 (y + x)) ≤ .ofReal (band ^ 2816) * .ofReal (f x) := by
    have e : gauss₂ s1 s2 = indep₂ (fun _ => gauss s1) fun _ => gauss s2 := rfl
    simp only [e, Gauss.mean_indep₂, Gauss.indep₂_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply, mean_mul, mean_mul_const]
    rw [Gauss.mean_each_prod (fun _ => gauss s1) fun i z => gauss s1 0 (z + x.1 i),
      Gauss.mean_each_prod (fun _ => gauss s2) fun i z => gauss s2 0 (z + x.2 i)]
    refine (mul_le_mul' (prod_le_prod' fun i _ => shifted h1 (x.1 i)) (prod_le_prod' fun i _ => shifted h2 (x.2 i))).trans_eq ?_
    have b := band_pos
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => mul_nonneg b.le (density_nonneg p1.le _),
      ← ENNReal.ofReal_prod_of_nonneg fun i _ => mul_nonneg b.le (density_nonneg p2.le _),
      ← ENNReal.ofReal_mul (prod_nonneg fun i _ => mul_nonneg b.le (density_nonneg p1.le _)),
      ← ENNReal.ofReal_mul (by positivity), prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, card_univ, card_univ,
      Fintype.card_fin, Fintype.card_fin, mul_mul_mul_comm, ← pow_add]
  rw [collide _ _ fun x y => (HintMlwe.image_add A x y).symm]
  refine (ENNReal.tsum_le_tsum fun x => mul_le_mul_right (inner x) _).trans_eq ?_
  have g0 (x : Pair) : 0 ≤ if image A x = 0 then f x else 0 := by split_ifs; exacts [f0 x, le_rfl]
  have c : cosetMass A (fun _ => √2 * s1, fun _ => √2 * s2) 0 0 = ∑' x, if image A x = 0 then f x else 0 := rfl
  rw [ENNReal.ofReal_mul (pow_pos band_pos _).le, c, ENNReal.ofReal_tsum_of_nonneg g0
    (sm.of_nonneg_of_le g0 fun x => by split_ifs; exacts [le_rfl, f0 x]), ← ENNReal.tsum_mul_left]
  refine tsum_congr fun x => ?_
  unfold ind; split_ifs
  · rw [one_mul]
  · rw [zero_mul, ENNReal.ofReal_zero, mul_zero]
theorem dist_le {l : ℝ} (hl : 0 < l) : statDist (image A <$> gauss₂ s1 s2) (unif _) ≤
    l / 4 + (band ^ 2816 * (1 + epsA A (2 * s1 ^ 2) (2 * s2 ^ 2)) - 1) / (4 * l) := by
  have K : (0 : ℝ) < (q : ℝ) ^ 1536 := pow_pos (by norm_num [q]) _
  have e0 := epsA_nonneg A (v1 := 2 * s1 ^ 2) (v2 := 2 * s2 ^ 2) (by positivity) (by positivity)
  have b := pow_pos band_pos 2816
  have ev := (abs_le.1 (even_of_eps (A := A) (s1 := √2 * s1) (s2 := √2 * s2) (by positivity) (by positivity) le_rfl
    (fun _ => √2 * s1, fun _ => √2 * s2) 0 (fun _ => le_rfl) (fun _ => le_rfl) 0)).2
  rw [mul_pow, mul_pow, sq_sqrt two_pos.le] at ev
  refine Gauss.statDist_le_of_renyi_two _ _ (fun x => (unif_vec x).trans_ne (ENNReal.ofReal_pos.2 (inv_pos.2 K)).ne')
    (mul_nonneg b.le (add_nonneg zero_le_one e0)) ?_ hl
  have e : renyi 2 (image A <$> gauss₂ s1 s2) (unif _) =
      .ofReal ((q : ℝ) ^ 1536) * ∑' t, (gauss₂ s1 s2).map (image A) t * (gauss₂ s1 s2).map (image A) t := by
    rw [renyi, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun t => ?_
    rw [unif_vec, show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_two, ENNReal.ofReal_inv_of_pos K,
      ENNReal.div_eq_inv_mul, inv_inv, sq]
    rfl
  rw [e]
  refine (mul_le_mul_right (collide_le h1 h2 A) _).trans ?_
  rw [← ENNReal.ofReal_mul K.le, mul_left_comm]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.1 ev) b.le)
omit h1 h2
theorem band_pow : band ^ 2816 ≤ 1 + 1 / 2 ^ 480 := by
  have d := delta_small
  have d0 := Gauss.delta_nonneg 100
  have b : band ≤ 1 + 4 / 2 ^ 500 := by
    rw [band, div_le_iff₀ (pow_pos rest_pos 2)]
    have s : (1 : ℝ) / 2 ^ 500 ≤ 1 / 100 := by norm_num
    rw [show (4 : ℝ) / 2 ^ 500 = 4 * (1 / 2 ^ 500) by ring]
    generalize (1 : ℝ) / 2 ^ 500 = e at *
    generalize Gauss.delta 100 = x at *
    nlinarith [mul_nonneg (d0.trans d) (d0.trans d), mul_le_mul d s (d0.trans d) (d0.trans d), mul_nonneg d0 d0,
      mul_le_mul_of_nonneg_left s d0]
  calc band ^ 2816 ≤ exp (4 / 2 ^ 500) ^ 2816 :=
        pow_le_pow_left₀ band_pos.le (b.trans (by linarith [add_one_le_exp (4 / 2 ^ 500 : ℝ)])) _
    _ = exp (2816 * (4 / 2 ^ 500)) := by rw [← exp_nat_mul]; norm_num
    _ ≤ _ := by
      have := abs_le.1 (abs_exp_sub_one_le (x := 2816 * (4 / 2 ^ 500)) (by rw [abs_of_pos (by positivity)]; norm_num))
      rw [abs_of_pos (by positivity)] at this
      have : (2 : ℝ) * (2816 * (4 / 2 ^ 500)) ≤ 1 / 2 ^ 480 := by norm_num
      linarith
theorem certificate : certified (2 * (6855 : ℚ) ^ 2) (2 * (739 : ℚ) ^ 2) 440 = true := by decide +kernel
theorem mean_ofReal_le {α : Type} [Fintype α] [Nonempty α] {f : α → ℝ} (h0 : ∀ a, 0 ≤ f a) {c : ℝ}
    (h : (∑ a, f a) / (Fintype.card α : ℝ) ≤ c) : mean (unif α) (fun a => .ofReal (f a)) ≤ .ofReal c := by
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h)
  rw [mean_unif, ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 Fintype.card_pos), ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun a _ => h0 a]
theorem wide : Wide := by
  have m := (mean_eps_le (v1 := 2 * 6855 ^ 2) (v2 := 2 * 739 ^ 2) (by norm_num)).trans (by
    have := certified_sound (by norm_num) (by norm_num) certificate
    push_cast at this; exact this)
  have e0 := fun A => epsA_nonneg A (v1 := 2 * 6855 ^ 2) (v2 := 2 * 739 ^ 2) (by norm_num) (by norm_num)
  have m' : mean (unif Common.Mat) (fun A => .ofReal (epsA A (2 * 6855 ^ 2) (2 * 739 ^ 2))) ≤ .ofReal (1 / 2 ^ 440) :=
    mean_ofReal_le (α := Smoothing.Mat) e0 m
  have b := band_pow
  have b0 := pow_pos band_pos 2816
  have one (A : Common.Mat) : ENNReal.ofReal (statDist (image A <$> gauss₂ 6855 739) (unif _)) ≤
      .ofReal (1 / 2 ^ 221 + 1 / 2 ^ 260) + .ofReal (2 ^ 217 * (1 + 1 / 2 ^ 480)) *
        .ofReal (epsA A (2 * 6855 ^ 2) (2 * 739 ^ 2)) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity) (e0 A))]
    refine ENNReal.ofReal_le_ofReal ((dist_le (by norm_num) (by norm_num) A (l := 1 / 2 ^ 219) (by positivity)).trans ?_)
    have := mul_le_mul_of_nonneg_right b (show 0 ≤ 1 + epsA A (2 * 6855 ^ 2) (2 * 739 ^ 2) by linarith [e0 A])
    generalize epsA A (2 * 6855 ^ 2) (2 * 739 ^ 2) = x at *
    generalize band ^ 2816 * (1 + x) = y at *
    rw [show (y - 1) / (4 * (1 / 2 ^ 219)) = 2 ^ 217 * (y - 1) by ring]
    have : (2 : ℝ) ^ 217 * (1 / 2 ^ 480) ≤ 1 / 2 ^ 260 := by norm_num
    have : (1 : ℝ) / 2 ^ 219 / 4 = 1 / 2 ^ 221 := by norm_num
    linarith
  refine (mean_mono _ fun A _ => one A).trans ?_
  rw [mean_add, mean_const, mean_mul]
  refine (add_le_add le_rfl (mul_le_mul_right m' _)).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)
end Flurry.Pool
