import Graupel.LockHides.Proof.Rows
import Graupel.Proof.LastMessage.EndDefs
open Common.Hop Graupel.Proof.Figures Graupel.Proof.Hops Graupel.Proof.Sign Graupel.Proof.Signer Graupel.Rejection Shared.MldsaGraupel
/-! # Graupel: the verdict as two coins, and the keys on which this holds -/
noncomputable section
namespace Graupel.LastMessage.End
open Classical Function Common Graupel.Proof.Hops.Tool Graupel.Proof.Sign MeasureTheory
open Graupel.Proof.Games
open Common.Hop (val)
open Graupel.Proof.Figures (coin gaussAt)
open Graupel (RealPair)
open Graupel.Proof.Hops.Core (avg_bind' avg_le_of_le avg_mul avg_add)
open Graupel.Proof.Signer.W.Chain.Dither (gauss_ge lattice_le)
open scoped ENNReal
attribute [local irreducible] least offsetPoint firstGood
variable (C : Caps) (E : Engine)

/-! ## Coins -/
theorem coin_apply {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (b) : Proof.Figures.coin a b = .ofReal (if b then a else 1 - a) := by
  have e : min (ENNReal.ofReal a) 1 = .ofReal a := min_eq_left (ENNReal.ofReal_le_one.2 h1)
  cases b
  · simp only [Proof.Figures.coin, Rime.coin, PMF.ofFintype_apply, e, Bool.false_eq_true, if_false]
    rw [ENNReal.ofReal_sub _ h0, ENNReal.ofReal_one]
  · simp only [Proof.Figures.coin, Rime.coin, PMF.ofFintype_apply, e, if_true]
theorem avg_coin {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) (F : Bool → ℝ≥0∞) :
    Common.avg (Proof.Figures.coin a) F = .ofReal a * F true + .ofReal (1 - a) * F false := by
  rw [Common.avg, tsum_bool, coin_apply h0 h1, coin_apply h0 h1, add_comm]; rfl
theorem most_pos : 0 < most := by norm_num [most]
theorem most_lt : most < 1 := by norm_num [most]
theorem coin_split {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ most) :
    Proof.Figures.coin p = (Proof.Figures.coin most).bind fun d => if d then Proof.Figures.coin (p / most) else .pure false := by
  have a := most_pos; have b := most_lt
  have q0 : 0 ≤ p / most := by positivity
  have q1 : p / most ≤ 1 := (div_le_one a).2 h1
  have e : most * (p / most) = p := by field_simp
  ext x
  rw [PMF.bind_apply, tsum_bool, coin_apply a.le b.le, coin_apply a.le b.le, coin_apply h0 (by linarith)]
  simp only [Bool.false_eq_true, if_false, if_true, coin_apply q0 q1]
  cases x
  · simp only [Bool.false_eq_true, if_false, PMF.pure_apply_self, mul_one]
    rw [← ENNReal.ofReal_mul a.le, ← ENNReal.ofReal_add (by linarith) (mul_nonneg a.le (by linarith)), mul_sub, e]
    congr 1; ring
  · rw [PMF.pure_apply_of_ne _ _ (by decide), mul_zero, zero_add, if_pos rfl, if_pos rfl, ← ENNReal.ofReal_mul a.le, e]

/-! ## Keys -/
/-- The matrix meets no stop, and the rounding vector is short. -/
def Fine (k : Proof.Sign.Plain) : Prop := SetAt.Good k.pk.A ∧ ∀ i, |k.r i| ≤ 64
theorem tilt_le {c : Challenge} (hc : GoodChallenge c) {r : Fin 128 → ℝ} (hr : ∀ i, |r i| ≤ 64) {g : ℝ} (g1 : g ≤ 0.5675) :
    g * Real.exp (-Rejection.slope * ∑ k, autocorrelation c k * r k) ≤ most := by
  have w (k) : |(autocorrelation c k : ℝ)| ≤ 12 := by
    by_cases h : k = 0
    · simp [autocorrelation, h]
    · exact_mod_cast hc.2.2.1 k h
  have pos : 0 < Rejection.slope := by norm_num [Rejection.slope]
  have sum : |∑ k, (autocorrelation c k : ℝ) * r k| ≤ 128 * (12 * 64) := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_card_nsmul _ _ (12 * 64) fun k _ => ?_).trans_eq (by simp))
    rw [abs_mul]; exact mul_le_mul (w k) (hr k) (abs_nonneg _) (by norm_num)
  have small : |-Rejection.slope * ∑ k, (autocorrelation c k : ℝ) * r k| ≤ 1 / 2 ^ 18 := by
    rw [abs_mul, abs_neg, abs_of_pos pos]
    exact (mul_le_mul_of_nonneg_left sum pos.le).trans (by norm_num [Rejection.slope])
  have e := (abs_le.1 ((Real.abs_exp_sub_one_le (small.trans (by norm_num))).trans
    (mul_le_mul_of_nonneg_left small zero_le_two))).2
  exact (mul_le_mul g1 (sub_le_iff_le_add.1 e) (Real.exp_pos _).le (by norm_num)).trans (by norm_num [most])
theorem gauss_far {s : ℝ} (hs : 3 ≤ s) {z : ℤ} (h : 32 * s < |(z : ℝ)|) :
    gauss s 0 z ≤ .ofReal (1 / 2 ^ 230) * gauss (2 * s) 0 z := by
  have s0 : 0 < s := by linarith
  have d : Gauss.delta 3 ≤ 1 / 3 := Gauss.delta_three_le.trans ((Real.rpow_le_rpow_of_exponent_le one_le_two
    (by norm_num : (-(255.2 : ℝ)) ≤ -2)).trans (by rw [Real.rpow_neg zero_le_two]; norm_num))
  have a := (Gauss.theta_mem (by norm_num : (0 : ℝ) < 3) hs 0).1
  have b := (Gauss.theta_mem (by norm_num : (0 : ℝ) < 3) (by linarith : 3 ≤ 2 * s) 0).2
  have c : 0 < s * √(2 * Real.pi) := by have := Real.pi_pos; positivity
  have t : Gauss.theta (2 * s) 0 ≤ 4 * Gauss.theta s 0 := by nlinarith
  have r : Gauss.rho s (z - 0) ≤ 1 / 2 ^ 232 * Gauss.rho (2 * s) (z - 0) := by
    have e : Real.exp (-232) ≤ 1 / 2 ^ 232 := by
      rw [Real.exp_neg, one_div, show (232 : ℝ) = (232 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp 1]) _)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right e (Gauss.rho_pos ..).le)
    rw [Gauss.rho, Gauss.rho, ← Real.exp_add, Real.exp_le_exp, sub_zero, div_le_iff₀ (by positivity)]
    have q : (32 * s) ^ 2 ≤ (z : ℝ) ^ 2 := (pow_le_pow_left₀ (by positivity) h.le 2).trans_eq (sq_abs _)
    have : (-232 + -(z : ℝ) ^ 2 / (2 * (2 * s) ^ 2)) * (2 * s ^ 2) = -464 * s ^ 2 - z ^ 2 / 4 := by field_simp; ring
    rw [this]; nlinarith
  rw [Gauss.gauss_apply s0.ne', Gauss.gauss_apply (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_div_assoc, div_le_div_iff₀ (Gauss.theta_pos s0 0) (Gauss.theta_pos (by positivity) 0)]
  exact (mul_le_mul r t (Gauss.theta_pos (by positivity) 0).le (mul_nonneg (by positivity) (Gauss.rho_pos ..).le)).trans_eq
    (by ring)
/-- The normal vector leaves [-64, 64] with a chance under 2^-200. -/
theorem normal_far : Common.avg (gridGaussian 400) (fun r => if ∀ k, |r k| ≤ 64 then 0 else 1) ≤ .ofReal (1 / 2 ^ 200) := by
  let p : PMF ℝ := (gauss (2 * 2 ^ 400)).map fun z => (z : ℝ) / 2 ^ 400
  have one : Common.avg p (fun x => if |x| ≤ 64 then 0 else 1) ≤ .ofReal (1 / 2 ^ 230) := by
    refine ((Core.avg_map ..).trans (Core.avg_map _ Int.cast _)).trans_le ((ENNReal.tsum_le_tsum fun z => ?_).trans_eq
      (ENNReal.tsum_mul_left.trans ((congrArg _ (gauss (2 * (2 * 2 ^ 400)) 0).tsum_coe).trans (mul_one _))))
    beta_reduce
    split_ifs with h
    · rw [mul_zero]; exact zero_le
    · rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 400), not_le, lt_div_iff₀ (by positivity)] at h
      have big : (2 : ℝ) ^ 1 ≤ 2 ^ 400 := pow_le_pow_right₀ one_le_two (by decide)
      rw [mul_one]
      generalize (2 : ℝ) ^ 400 = n at h big ⊢
      exact gauss_far (by linarith) (by linarith)
  have sum : Common.avg (gridGaussian 400) (fun r => ∑ k, if |r k| ≤ 64 then 0 else 1) = ∑ _k : Fin 128, Common.avg p fun x => if |x| ≤ 64 then 0 else 1 := by
    simp only [Common.avg, Finset.mul_sum]
    refine (Summable.tsum_finsetSum fun _ _ => ENNReal.summable).trans (Finset.sum_congr rfl fun k _ => ?_)
    exact (Core.avg_map (gridGaussian 400) (· k) fun x => if |x| ≤ 64 then 0 else 1).symm.trans
      (congrArg (Common.avg · _) (Lock.each_at p k))
  refine (avg_le_avg fun r _ => ?_).trans (sum.le.trans ((Finset.sum_le_card_nsmul _ _ _ fun _ _ => one).trans ?_))
  · split_ifs with h
    · exact zero_le
    · obtain ⟨k, hk⟩ := not_forall.1 h
      exact (if_neg hk).ge.trans (Finset.single_le_sum (f := fun k => if |r k| ≤ 64 then (0 : ℝ≥0∞) else 1)
        (fun _ _ => zero_le) (Finset.mem_univ k))
  · rw [Finset.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
theorem fine_few (bits : C.bits = 400) : Common.avg (Key.keys C) (fun k => if Fine k then 0 else 1) ≤ .ofReal (1 / 2 ^ 198) := by
  have a := SetAt.good_few
  rw [SetAt.chance_avg] at a
  calc _ ≤ Common.avg (unif Mat) fun A => (if ¬ SetAt.Good A then 1 else 0) + ENNReal.ofReal (1 / 2 ^ 200) := by
        rw [Key.keys, avg_bind']
        refine avg_le_avg fun A _ => (avg_bind' ..).trans_le ((avg_le_avg fun T _ => ?_).trans (avg_const ..).le)
        refine (avg_bind' ..).trans_le ((avg_le_avg fun rho _ => (Core.avg_map ..).trans_le ?_).trans (avg_const ..).le)
        by_cases g : SetAt.Good A
        · rw [bits]
          refine le_add_left (le_trans (avg_le_avg fun r _ => ?_) normal_far)
          simp only [Fine, g, true_and, le_refl]
        · refine le_add_right ((avg_le_avg fun r _ => ?_).trans (avg_const ..).le)
          simp only [Fine, g, false_and, if_false, not_false_eq_true, if_true, le_refl]
    _ ≤ .ofReal (eSmooth + eApart) + .ofReal (1 / 2 ^ 200) := by rw [avg_add, avg_const]; exact add_le_add ((avg_le_avg fun A _ => by by_cases g : SetAt.Good A <;> simp [g]).trans a) le_rfl
    _ ≤ _ := by
        have less {m n : ℕ} (h : m ≤ n) : (1 / 2 ^ n : ℝ) ≤ 1 / 2 ^ m :=
          one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two h)
        have e : eApart ≤ 1 / 2 ^ 200 := less (m := 200) (n := 4400) (by decide)
        rw [← ENNReal.ofReal_add (by unfold eSmooth eApart; positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        unfold eSmooth; generalize eApart = x at e; norm_num at e ⊢; linarith

/-! ## The law of w on an accepted attempt -/
theorem blur_le_gauss {g d : ℝ} (hg : 0 < g) (hd : 0 < d) (h : g ^ 2 + 9 ≤ d ^ 2) (μ : ℝ) (z : ℤ) :
    .ofReal (1 - Gauss.delta 3) * blurred g d μ z ≤ .ofReal (1 + Gauss.delta 3) * gauss d μ z := by
  have three : 3 ≤ √(d ^ 2 - g ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have conv := dens_conv hg (lt_of_lt_of_le (by norm_num) three) hd
    (by rw [Real.sq_sqrt (by linarith)]; ring) (z - μ)
  refine le_trans ?_ (conv.le.trans (gauss_ge (by nlinarith) μ z))
  rw [blur_apply, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun t => (gauss_le three (μ + g * t) z).trans_eq (by rw [sub_add_eq_sub_sub])
theorem blend_le {dev : ℝ × ℝ} (h : WideEnough dev) (μ : RealPair) (y : Pair) :
    noisyResponse dev μ y ≤ .ofReal phi * gaussAt dev.1 dev.2 μ y := by
  have one {n : ℕ} {f g : Fin n → ℝ≥0∞} {a c : ℝ≥0∞} (h : ∀ k, a * f k ≤ c * g k) : a ^ n * ∏ k, f k ≤ c ^ n * ∏ k, g k := by
    simpa only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin] using
      Finset.prod_le_prod' fun k (_ : k ∈ Finset.univ) => h k
  have join (a x y : ℝ≥0∞) : a ^ (5 * 256) * x * (a ^ (6 * 256) * y) = a ^ 2816 * (x * y) := by
    rw [mul_mul_mul_comm, ← pow_add]
  obtain ⟨⟨a, a'⟩, b, b'⟩ := gains h
  have both := mul_le_mul' (one fun k => blur_le_gauss a h.pos.1 a' (μ.1 k) (y.1 k))
    (one fun k => blur_le_gauss b h.pos.2 b' (μ.2 k) (y.2 k))
  have d0 := Gauss.delta_nonneg 3
  rw [join, join, ← ENNReal.ofReal_pow lower_le.2, ← ENNReal.ofReal_pow (by linarith)] at both
  rw [gaussAt, noisyResponse, pair_apply, pair_apply, each_apply, each_apply, each_apply, each_apply, phi_eq,
    mul_comm (ENNReal.ofReal _), mul_assoc]
  refine (ENNReal.mul_le_iff_le_inv (by simp; norm_num) ENNReal.ofReal_ne_top).1 ?_
  exact (mul_le_mul_left (ENNReal.ofReal_le_ofReal lower_le.1) _).trans
    (both.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal lattice_le) _))
theorem avg_accepted {A : Mat} (G : Smooth A) {dev : ℝ × ℝ} (W : WideEnough dev) (μ : RealPair) (u : Vec 6 Fq) (F : Vec 6 Fq → ℝ≥0∞) :
    Common.avg (noisyResponse dev μ) (fun Z => F (image A Z - u)) ≤ .ofReal phi * .ofReal phi * Common.avg (unif (Vec 6 Fq)) F := by
  refine (avg_le_of_le (blend_le W μ) _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_right ((avg_image G W μ fun w => F (w - u)).trans_eq (congrArg _ ?_)) _
  refine Eq.trans (tsum_congr fun w => ?_) ((Equiv.subRight u).tsum_eq fun w => unif (Vec 6 Fq) w * F w)
  rw [Proof.Signer.W.Chain.Dither.unif_w, Proof.Signer.W.Chain.Dither.unif_w, Equiv.subRight_apply]

/-! ## The simulator is the game with two tables -/
variable (G : (z : Proof.Sign.Inner) → z.Ans) {k : Proof.Sign.Plain} (cap : ∀ l, 0 ≤ E.g l ∧ E.g l ≤ 0.5675) (fine : Fine k)
include cap fine
theorem mock_split (x : Open) (b) {c} (hc : GoodChallenge c) :
    E.mock k.r b x.k c x.dev x.u = (Proof.Figures.coin most).bind fun d => outcome E k x b d c := by
  have e (d : Bool) : outcome E k x b d c = E.P0.bind fun l => (if d then
      Proof.Figures.coin (E.g l * Real.exp (-Rejection.slope * ∑ i, autocorrelation c i * k.r i) / most) else .pure false).bind fun acc =>
        Rejection.outcome l acc x.dev (scaledNonce (E.nonce b x.k) - x.u) := by
    cases d
    · simp only [outcome, Bool.false_eq_true, if_false, PMF.pure_bind, Rejection.outcome]; rfl
    · rfl
  simp only [e]
  rw [PMF.bind_comm, Engine.mock, Engine.flag, PMF.bind_bind]
  refine congrArg _ (funext fun l => ?_)
  rw [PMF.bind_map, ← PMF.bind_bind, ← coin_split (mul_nonneg (cap l).1 (Real.exp_pos _).le) (tilt_le hc fine.2 (cap l).2)]
  rfl
theorem after_split (x : Open) (b o c) : after k.pk.A k.T o c (fun c => E.mock k.r b x.k c x.dev x.u) =
    (Proof.Figures.coin most).bind fun d => after k.pk.A k.T o c (outcome E k x b d) := by
  unfold after
  cases e : firstGood c with
  | none => exact (PMF.bind_const ..).symm
  | some j => simp only [Option.elim]; rw [mock_split E cap fine x b (pick_ok e), PMF.bind_bind]
omit cap fine in
theorem vis_moved (d s y o) : vis (moved d s y o) = (vis s).put y o := funext fun z => by
  have put (T : Cover) (h : ¬ ∃ j, y j = z) : T.put y o z = T z :=
    Proof.Signer.W.Chain.Dither.writes_off (y := y) o _ (fun j _ e => h ⟨j, e⟩) T
  have at' (l : List (Fin 16)) (h : ∃ j ∈ l, y j = z) : ∃ v, ∀ T : Cover, l.foldl (fun T j => update T (y j) (some (o j))) T z = some v := by
    induction l with
    | nil => obtain ⟨_, h, -⟩ := h; cases h
    | cons a l ih =>
      by_cases u : ∃ j ∈ l, y j = z
      · exact (ih u).imp fun v e T => e _
      · obtain ⟨j, m, rfl⟩ := h
        obtain rfl := (List.mem_cons.1 m).resolve_right fun m => u ⟨j, m, rfl⟩
        exact ⟨o j, fun T => (Proof.Signer.W.Chain.Dither.writes_off (y := y) o l (fun i m e => u ⟨i, m, e⟩) _).trans (update_self ..)⟩
  by_cases h : ∃ j, y j = z
  · obtain ⟨v, e⟩ := at' (List.finRange 16) (h.imp fun j e => ⟨List.mem_finRange j, e⟩)
    cases d <;> simp only [vis, moved, Cover.put, e, erase, h, if_true, Bool.false_eq_true, if_false, Option.none_or, Option.some_or]
  · cases d <;> simp only [vis, moved, put _ h, erase, h, if_true, Bool.false_eq_true, if_false]
theorem opens_split (x mu b) (s : Covers) : fixed G ((Proof.Sign.simulated C E call k).opens x mu b (vis s)) =
    (fixed G ((twin C E true k).opens x mu b s)).map fun r => (r.1, r.2.1, vis r.2.2) := by
  have e : fixed G ((Proof.Sign.simulated C E call k).opens x mu b (vis s)) = values.bind fun o =>
      (after k.pk.A k.T o (ballsOf (seen G (vis s)) o) fun c => E.mock k.r b x.k c x.dev x.u).map fun r =>
        (r.1, r.2, (vis s).put (x.cells k.pk.A mu r.1) o) := by
    refine congrArg _ (funext fun o => (yields_balls (yields_vis G _) _ _).trans ((fixed_map ..).trans (congrArg _ ?_)))
    unfold after
    cases firstGood (ballsOf (seen G (vis s)) o) <;> rfl
  rw [e, fixed_twin, PMF.map_bind]
  simp only [after_split E cap fine, PMF.map_bind, opening, PMF.map_comp, comp_def, vis_moved]
  exact PMF.bind_comm ..
theorem serve_split' (x) (s : Board E) : fixed G ((Proof.Sign.simulated C E call k).serve C k.pk x (s.1, vis s.2)) =
    (answers C E G k true x s).map fun r => (r.1, r.2.1, vis r.2.2) := by
  obtain ⟨t, s⟩ := s
  unfold answers
  rcases x with z | nb | x | x
  · rw [serve_ora, serve_ora, fixed_map, fixed_map, PMF.map_comp]; rfl
  · rw [serve_more, serve_more]
    show fixed G (_ <$> fresh C E nb _ (vis s)) = (fixed _ (_ <$> fresh C E nb _ s)).map _
    unfold fresh; split_ifs
    · simp only [fixed_map, Core.Anew.fixed_sample, PMF.map_comp]; rfl
    · simp only [fixed_map, fixed_pure, PMF.pure_map]; rfl
  · by_cases h : ∃ b, Ready C x t b
    swap; · rw [serve_refused _ C _ _ (not_exists.1 h), serve_refused _ C _ _ (not_exists.1 h), fixed_pure, fixed_pure, PMF.pure_map]
    obtain ⟨b, h⟩ := h
    cases e : x.m with
    | none => rw [serve_split _ C _ _ h e, serve_split _ C _ _ h e, fixed_map, fixed_map, PMF.map_comp]; rfl
    | some m =>
      rw [serve_opens _ C _ _ h e, serve_opens _ C _ _ h e, yields_digest (hash := (twin C E true k).hash s) (yields_vis _ _),
        yields_digest (hash := (Proof.Sign.simulated C E call k).hash (vis s)) (yields_vis _ _), fixed_bind, fixed_bind,
        opens_split C E G cap fine, PMF.bind_map, PMF.map_bind]
      exact congrArg _ (funext fun r => by simp only [comp, fixed_pure, PMF.pure_map])
  · by_cases h : ∃ n a z, t.stage x.τ = .ready n a z
    swap
    · have h' (n a z) : t.stage x.τ ≠ .ready n a z := fun e => h ⟨n, a, z, e⟩
      rw [serve_locked _ C _ _ h', serve_locked _ C _ _ h', fixed_pure, fixed_pure, PMF.pure_map]
    obtain ⟨n, a, z, h⟩ := h
    rw [serve_lock _ C _ _ h, serve_lock _ C _ _ h, fixed_map, fixed_map, PMF.map_comp]; rfl
end Graupel.LastMessage.End
