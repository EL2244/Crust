import Ogive.Proof.Attempt.Cosets
import RimeCapped.Proof.BasicsGrid
/-! # Draws on a grid -/
noncomputable section
namespace Ogive
open Classical Function Common Real
open Finset hiding image
open scoped ENNReal
open Rime.Constants (wide Good ec eps RealPair ix)
open Rime.Lemmas.Hybrids (Nd rho nsq)
open RimeCapped
variable {β : Type} {ρ : Row} {A : Mat} {h V : ℕ}

theorem Nd_prod {ι : Type} [Fintype ι] {σ : ι → ℝ} (hσ : ∀ i, 0 < σ i) (x : ι → ℝ) : Nd σ x = ∏ i, dens (σ i ^ 2) (x i) := by
  rw [Nd, rho, nsq, neg_div, sum_div, ← sum_neg_distrib, exp_sum, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [RimeCapped.dens, sqrt_mul (x := 2 * π) (by positivity), sqrt_sq (hσ i).le, div_pow, div_div, neg_div, mul_comm 2 (σ i ^ 2), mul_comm √(2 * π),
    div_eq_inv_mul (exp _)]
theorem bell_prod (hh : 0 < h) (hV : 0 < V) (m : RealPair) (y : Pair) :
    bell h V m y = (∏ i, dens (h * (32 * V)) (y.1 i - m.1 i)) * ∏ p, dens (h * V) (y.2 p - m.2 p) := by
  rw [bell_eq, Nd_prod (sig_pos hh hV), Fintype.prod_sum_type, ← finProdFinEquiv.prod_comp, ← finProdFinEquiv.prod_comp]
  simp only [Rime.Lemmas.Ring.blk_inl, Rime.Lemmas.Ring.blk_inr, Rime.Constants.ix_inl, Rime.Constants.ix_inr]
  rw [sq_sqrt (by positivity), sq_sqrt (by positivity)]
theorem normaliser_mono {v v' N : ℝ} (hv : 0 < v) (l : v ≤ v') {d : ℕ} (h : ∀ u, normaliser d v u ≤ N) (u : ℝ) : normaliser d v' u ≤ N := by
  rcases l.eq_or_lt with rfl | l
  · exact h u
  have hb : 0 < v' := hv.trans l
  have hd := sub_pos.2 l
  refine normaliser_le_of (a := v * v' / (v' - v)) (by positivity) hb (fun u => ?_) u
  rw [show v * v' / (v' - v) * v' / (v * v' / (v' - v) + v') = v by field_simp; ring]
  exact h u
theorem total_le {v : ℝ} (hv : 4 ≤ v) (u : ℝ) : total v u ≤ 1 + 1 / 2 ^ 30 := by
  have v0 : 0 < v := by linarith
  have d : Gauss.delta 2 ≤ 1 / 2 ^ 30 := (Gauss.delta_two_le.trans (rpow_le_rpow_of_exponent_le one_le_two (z := -30) (by norm_num))).trans_eq
    (by rw [rpow_neg zero_le_two, one_div]; norm_num)
  have t := (Gauss.theta_mem two_pos (s := √v) (le_sqrt_of_sq_le (by linarith)) u).2
  simp only [total, dens_eq_rho v0]
  rw [tsum_div_const, div_le_iff₀ (by positivity), mul_comm (2 * π), sqrt_mul v0.le]
  exact t.trans ((mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans_eq (mul_comm ..))

theorem given_all {p : PMF β} {E : β → Prop} (hE : ∀ x, E x) : given p E = p := PMF.ext fun x => by
  have e : p.toOuterMeasure {x | E x} = 1 := (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 fun x _ => hE x
  rw [given_apply (e.trans_ne one_ne_zero), e, if_pos (hE x), inv_one, mul_one]
theorem some_map_apply (p : PMF β) (b : β) : (some <$> p) (some b) = p b := Rime.Constants.map_inj_apply (Option.some_injective β) p b
theorem isSome_some (p : PMF β) : (Option.isSome <$> (some <$> p)) true = 1 := by simp only [isSome_true, some_map_apply, p.tsum_coe]
theorem sure_some [Inhabited β] (p : PMF β) : sure (some <$> p) = p := PMF.ext fun b => by
  rw [sure_apply ((isSome_some p).trans_ne one_ne_zero), isSome_some, some_map_apply, div_one]
theorem sure_tries [Inhabited β] {p : PMF (Option β)} {n : ℕ} (hn : p none ^ n < 1) : sure (tries p n) = sure p := PMF.ext fun b => by
  have z : 1 - p none ^ n ≠ 0 := (tsub_pos_of_lt hn).ne'
  rw [sure_apply ((isSome_tries p n).trans_ne z), isSome_tries, tries_some_eq, mul_comm, ENNReal.mul_div_cancel_right z (by simp)]

/-- One draw of the simulator on a grid. -/
def draw (ρ : Row) (A : Mat) (h : ℕ) (m : RealPair) (t : Vec 6 Fq) : PMF (Option Pair) := do
  let z ← each _ fun i => gauss √(h * (32 * ρ.V)) (m.1 i)
  let x ← each _ fun p => roundTo ρ.step (h * ρ.V) ρ.norm ((A.app (modq z) - t) p) (m.2 p)
  pure ((every x).map (z, ·))
variable (m : RealPair) (t : Vec 6 Fq)
theorem draw_prod (y : Pair) : draw ρ A h m t (some y) = (∏ i, gauss √(h * (32 * ρ.V)) (m.1 i) (y.1 i)) *
    ∏ p, roundTo ρ.step (h * ρ.V) ρ.norm ((A.app (modq y.1) - t) p) (m.2 p) (some (y.2 p)) := by
  rw [← mean_ind_eq, draw, mean_bind', mean, tsum_eq_single y.1, Gauss.each_eq, ← every_each_some, map_apply', mean_bind']
  · refine congrArg₂ (· * ·) rfl (mean_congr _ fun x _ => (mean_pure' _ _).trans (ind_congr ?_))
    cases every x <;> simp [Prod.ext_iff]
  · intro z hz
    rw [mean_bind', mean_congr (g' := fun _ => 0), mean_const, mul_zero]
    refine fun x _ => (mean_pure' _ _).trans (ind_neg ?_)
    cases every x <;> simp [Prod.ext_iff, hz]
/-- The product of the normalisers of the first part and of the bounds N. -/
def scaleOf (ρ : Row) (h : ℕ) (m : RealPair) : ℝ := (∏ i, total (h * (32 * ρ.V)) (m.1 i)) * ρ.norm ^ 1536
variable (hV : 1183 ^ 2 < ρ.V) (hh : 1 ≤ h) (L0 : ρ.L ≠ 0) (hN : ∀ a, normaliser ρ.step ρ.V a ≤ ρ.norm)
include hV hh
theorem variances : (4 : ℝ) ≤ h * (32 * ρ.V) ∧ (0 : ℝ) < ρ.V ∧ (ρ.V : ℝ) ≤ h * ρ.V := by
  have a : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have b : (1183 ^ 2 : ℝ) < ρ.V := by exact_mod_cast hV
  exact ⟨by nlinarith, by linarith, by nlinarith⟩
include hN
theorem scaleOf_mem : 0 < scaleOf ρ h m ∧ scaleOf ρ h m ≤ 1.001 * ρ.norm ^ 1536 := by
  obtain ⟨a, b, -⟩ := variances hV hh
  have N0 := pow_pos (pos_of_normaliser_le b (hN 0)) 1536
  have p (i) : 0 < total (h * (32 * ρ.V)) (m.1 i) := total_pos (by linarith) _
  refine ⟨mul_pos (prod_pos fun i _ => p i) N0, mul_le_mul_of_nonneg_right ?_ N0.le⟩
  refine (prod_le_prod₀ (g := fun _ => exp (1 / 2 ^ 30)) (fun i _ => (p i).le) fun i _ =>
    (total_le a _).trans (by linarith [add_one_le_exp (1 / 2 ^ 30 : ℝ)])).trans ?_
  rw [← exp_sum, sum_const, card_univ, Fintype.card_fin]
  exact (exp_bound_div_one_sub_of_interval (by positivity) (by norm_num)).trans (by norm_num)
include L0
theorem draw_some (y : Pair) :
    draw ρ A h m t (some y) = .ofReal (scaleOf ρ h m)⁻¹ * (ind (ρ.OnGrid (image A y - t)) * .ofReal (bell h ρ.V m y)) := by
  obtain ⟨a, b, c⟩ := variances hV hh
  have v1 : (0 : ℝ) < h * (32 * ρ.V) := by linarith
  have v2 : (0 : ℝ) < h * ρ.V := by linarith
  have N0 := pos_of_normaliser_le b (hN 0)
  have g (p) : (A.app (modq y.1) - t) p + (y.2 p : Fq) = (image A y - t) p := by simp [Common.image, modq]; ring
  rw [draw_prod]
  simp only [gauss_sqrt v1, roundTo_some v2 (normaliser_mono b c hN _), g]
  by_cases k : ∀ p, OnGrid ρ.step ((image A y - t) p)
  swap
  · obtain ⟨p, hp⟩ := not_forall.1 k
    rw [ind_neg fun e => k (e.resolve_left L0), prod_eq_zero (mem_univ p) (if_neg hp), mul_zero, zero_mul, mul_zero]
  have n1 (i) : 0 ≤ dens (h * (32 * ρ.V)) (y.1 i - m.1 i) / total (h * (32 * ρ.V)) (m.1 i) := div_nonneg (dens_nonneg _ _) (total_pos v1 _).le
  simp only [if_pos (k _)]
  rw [ind_pos (.inr k), one_mul, ← ENNReal.ofReal_prod_of_nonneg fun i _ => n1 i,
    ← ENNReal.ofReal_prod_of_nonneg fun _ _ => div_nonneg (dens_nonneg _ _) N0.le, ← ENNReal.ofReal_mul (prod_nonneg fun i _ => n1 i),
    ← ENNReal.ofReal_mul (inv_pos.2 (scaleOf_mem m hV hh hN).1).le, prod_div_distrib, prod_div_distrib, div_mul_div_comm, prod_const, card_univ,
    Fintype.card_fin, bell_prod hh (by exact_mod_cast b), ← div_eq_inv_mul, scaleOf]
theorem draw_keep : (Option.isSome <$> draw ρ A h m t) true = .ofReal (scaleOf ρ h m)⁻¹ * gridSum ρ A h m t := by
  simp only [isSome_true, draw_some m t hV hh L0 hN, ENNReal.tsum_mul_left, gridSum]
omit hN in
theorem keep_ge (G : ρ.Gridded) (hA : Good A) : .ofReal 0.0598 ≤ (Option.isSome <$> draw ρ A h m t) true := by
  obtain ⟨-, hN, k⟩ := G.resolve_left L0
  obtain ⟨s0, s1⟩ := scaleOf_mem m hV hh hN
  have N0 := pow_pos (pos_of_normaliser_le (variances hV hh).2.1 (hN 0)) 1536
  have e : eps ≤ 1 / 1000 := by
    unfold eps; rw [zpow_neg, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) (by norm_num)
  rw [draw_keep m t hV hh L0 hN]
  refine le_trans ?_ (mul_le_mul_right (gridSum_mem G hA hh hV.le m t).1 _)
  rw [low, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (inv_pos.2 s0).le, Row.card_value,
    Row.span_grid L0, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_pow, mul_pow (q : ℝ), le_div_iff₀ (mul_pos qpow_pos N0)] at k
  have Q := qpow_pos
  generalize (16 * ρ.L : ℝ) ^ 1536 = a at k ⊢
  generalize (q : ℝ) ^ 1536 = b at k Q ⊢
  generalize ρ.norm ^ 1536 = c at k s1 N0
  rw [← div_eq_inv_mul, le_div_iff₀ s0, ← mul_div_assoc, le_div_iff₀ Q]
  have := mul_pos Q N0
  nlinarith [mul_le_mul_of_nonneg_right s1 Q.le, mul_le_mul k (show (0.999 : ℝ) ≤ 1 - eps by linarith) (by norm_num) ((by positivity : (0 : ℝ) ≤ _).trans k)]
omit hV hh L0 hN
theorem stop_le {p : PMF (Option β)} (k : .ofReal 0.0598 ≤ (Option.isSome <$> p) true) : p none ^ 2 ^ 13 ≤ .ofReal (1 / 2 ^ 700) := by
  have e : p none ≤ .ofReal 0.9402 := by
    rw [none_eq_sub]
    refine (tsub_le_tsub_left k _).trans_eq ?_
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
  refine (pow_le_pow_left' e _).trans ?_
  rw [← ENNReal.ofReal_pow (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (0.9402 : ℝ) ^ 2 ^ 13 = (0.9402 ^ 117) ^ 70 * 0.9402 ^ 2 := by rw [← pow_mul, ← pow_add]; rfl
    _ ≤ (1 / 2 ^ 10) ^ 70 * 1 := by gcongr <;> norm_num
    _ = _ := by rw [mul_one, div_pow, one_pow, ← pow_mul]

theorem gridDraws : GridDraws := by
  intro ρ A hV G hA h m t hh law
  have V0 : 0 < ρ.V := lt_trans (by norm_num) hV
  obtain ⟨ap, g0, g1⟩ := onGrid_apply (A := A) G hh V0 m t
  obtain ⟨lo, hi⟩ := gridSum_mem G hA hh hV.le m t
  have l1 : low ≠ ⊤ := ENNReal.ofReal_ne_top
  have e0 : ENNReal.ofReal ec ≠ 0 := fun z => g0 (nonpos_iff_eq_zero.1 (hi.trans_eq (by rw [high_eq, z, zero_mul, mul_zero])))
  refine ⟨⟨fun v => ?_, fun v => ?_⟩, ?_⟩
  · rw [value_apply G hh V0, unif_apply]
    refine (mul_le_mul' (cosetSum_mem hA hh hV.le _ _).2 (ENNReal.inv_le_inv.2 lo)).trans_eq ?_
    rw [high_eq, ENNReal.mul_inv (.inl card_ne.1) (.inl card_ne.2), mul_mul_mul_comm, ENNReal.mul_inv_cancel low_ne_zero l1, mul_one]
  · rw [value_apply G hh V0, unif_apply]
    refine le_trans (le_of_eq ?_) (mul_le_mul_right (mul_le_mul' (cosetSum_mem hA hh hV.le _ _).1 (ENNReal.inv_le_inv.2 hi)) _)
    rw [← mul_assoc, ← high_eq, ENNReal.mul_inv (.inl card_ne.1) (.inl card_ne.2), mul_left_comm,
      ENNReal.mul_inv_cancel (a := high) (high_eq ▸ mul_ne_zero e0 low_ne_zero) ENNReal.ofReal_ne_top, mul_one]
  by_cases L0 : ρ.L = 0
  · rw [Core.drawOn, if_pos L0, if_pos L0, sure_some, none_eq_sub, isSome_some, tsub_self]
    exact ⟨le_rfl, (given_all fun _ => .inl L0).symm⟩
  have hN := (G.resolve_left L0).2.1
  have k := keep_ge m t hV hh L0 G hA
  have s := stop_le k
  have e : Core.drawOn ρ A h m t = tries (draw ρ A h m t) (2 ^ 13) := if_neg L0
  have half : ENNReal.ofReal (1 / 2 ^ 700) = 1 / 2 ^ 700 := by
    rw [ENNReal.ofReal_div_of_pos (pow_pos two_pos _), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [e, if_neg L0, tries_none, sure_tries (s.trans_lt (ENNReal.ofReal_lt_one.2 ((div_lt_one (pow_pos two_pos _)).2 (one_lt_pow₀ one_lt_two (by norm_num)))))]
  refine ⟨s.trans_eq half, PMF.ext fun y => ?_⟩
  have c0 : ENNReal.ofReal (scaleOf ρ h m)⁻¹ ≠ 0 := (ENNReal.ofReal_pos.2 (inv_pos.2 (scaleOf_mem m hV hh hN).1)).ne'
  rw [sure_apply ((ENNReal.ofReal_pos.2 (by norm_num)).trans_le k).ne', draw_some m t hV hh L0 hN, draw_keep m t hV hh L0 hN,
    ENNReal.mul_div_mul_left _ _ c0 ENNReal.ofReal_ne_top, div_eq_mul_inv]
  exact (ap y).symm
end Ogive
