import Pingo.Robust.Proof.Design.Short
import Pingo.Rate.Witness.Rate
import JointTest.Witness.Nonce

/-! # The bounds on the length of a nonce: premises that are met, and bounds that can be missed -/
noncomputable section
namespace Pingo.Robust.Witness.Short
open MeasureTheory Classical Real Common JointTest JointTest.Proof Common.Gauss Coin Robust.Proof.Design
open Finset hiding image
open scoped ENNReal

/-- On each of the three rows and for each set of at most `f` corrupt parties, the premises of `Short` hold with the printed rotations and the dealer on a ramp: at
some matrix each deal that passes the key check is good, and some team has an honest signer. -/
theorem short_met : limits.length = 3 ∧ ∀ x ∈ limits, ∀ C : Finset (Fin x.1.N), #C ≤ x.1.f →
    ∃ (_ : Nonempty Scores.KeptWords) (h : x.1.T < prime) (some : 0 < x.1.active) (U : Finset (Fin x.1.N)) (A : Mat), C ⊆ U ∧ #U = x.1.f ∧
      let K := rampOf x.1; let shape := Rate.rampRule x.1; let deal := given (K.deal x.1 shape) (AllPass x.1)
      let Γ := design x.1 h Scores.printed Pair (deal.map Prod.swap)
      (Γ.row, x.2) ∈ limits ∧ (∀ d ∈ deal.support, ∀ ρ, Scores.Good Γ C (K.handed shape U C) d.1 ((ρ, A), d.2)) ∧
      ∀ n m, ∃ T, ((test Γ C (K.handed shape U C) some n m).crew T).Nonempty := by
  refine ⟨rfl, fun x hx C few => ?_⟩
  have row := (limit_facts x hx).1
  have ramp : x.1.key = .ramp := (show ∀ x ∈ limits, x.1.key = .ramp by decide) x hx
  have size := Coin.Proof.rowSizes.2 _ row
  have := size.active; have := size.corrupt
  have kept := Scores.printedHolds.1
  obtain ⟨A, hA⟩ := JointTest.Witness.good_exists
  obtain ⟨first, rest⟩ := rampKey x.1 (Pingo.Witness.few_signers row) Scores.printed (rampOf x.1) (Rate.rampRule x.1) C _ row
    ((rampRows.1 _ row ramp).2.2.1 (7.2, 1.475) (by norm_num) le_rfl (by norm_num) le_rfl)
  obtain ⟨U, hC, hU⟩ := first few
  have proper := (rest U hC hU).1 Scores.printedHolds.2.1 (Rate.Witness.some_pass (Rate.rampRate _ row ramp).1)
  obtain ⟨T, -, hT⟩ := exists_subset_card_eq (s := (univ : Finset (Fin x.1.N))) (n := x.1.active)
    (by rw [card_univ, Fintype.card_fin]; omega)
  refine ⟨kept, _, by omega, U, A, hC, hU, hx, fun d hd ρ => ⟨proper.fits d.swap ((PMF.mem_support_map_iff _ _ _).2 ⟨d, hd, rfl⟩), hA⟩,
    fun _ _ => ⟨(⟨T, hT⟩, 0), card_pos.1 (lt_of_lt_of_le ?_ (le_card_sdiff C T))⟩⟩
  omega

variable {Γ : Family} {C : Finset (Party Γ)} {h : Handed Γ} {some : 0 < Γ.row.active} {κ : Dealt Γ} {k : KeyOnly.Key} {n m : ℕ}

theorem drawn_ne {d m : ℕ} {W : Type} [Finite W] {I : Images d W} {η : ℝ} {P : Glaze.Party d m} (μ : Measure (Glaze.Vec (m + 1)))
    [IsProbabilityMeasure μ] (h1 : η < 1) (z : Honest I η P) {y : Fin d → ℤ} (hy : I.image y ∈ I.good) : y ∈ (JointTest.drawn I P μ).support := fun e => by
  have mn := measurable_nonceLaw z.2.1 z.2.2 h1
  rw [JointTest.drawn, mix_apply _ mn, lintegral_eq_zero_iff (mn y)] at e
  obtain ⟨v, hv⟩ := e.exists
  beta_reduce at hv
  rw [nonceLaw_apply z.2.1 z.2.2 h1, if_pos hy] at hv
  exact mul_ne_zero (ENNReal.ofReal_pos.2 (normal_pos z.2.1 _)).ne' (ENNReal.inv_ne_zero.2 (over_ne z.2.2 h1 z.2.2.2.1 _).2) hv

theorem drawn_inside {m : ℕ} {A : Mat} {η : ℝ} {P : Glaze.Party (11 * 256) m} (μ : Measure (Glaze.Vec (m + 1))) [IsProbabilityMeasure μ]
    (h1 : η < 1) (z : Honest (images A) η P) {y : Fin (11 * 256) → ℤ} (hy : Inside (image A (parts y))) :
    y ∈ (JointTest.drawn (images A) P μ).support := by
  refine drawn_ne μ h1 z ?_
  rw [mem_good]; exact hy

theorem draw_ne (hr : Γ.row ∈ Coin.rows) (g : Scores.Good Γ C h κ k) (A) (i) (hi : i ∈ (test Γ C h some n m).crew A) (w) {y : Pair}
    (hy : Inside (image k.1.2 y)) : y ∈ (((test Γ C h some n m).draw κ k A i w).map (·.2)).support := by
  have := (latent_bounded (Γ.tw.turn w) (Γ.tw.shift w)).1
  obtain ⟨y, rfl⟩ : ∃ x, parts x = y := (partsEquiv ℤ).surjective y
  rw [draw_eq hr g A i hi]
  exact (PMF.mem_support_map_iff _ _ _).2 ⟨y, drawn_inside _ (by norm_num)
    (Scores.Proof.honest_zero hr g.2 (g.1.passes A.1 i (mem_sdiff.1 hi).1)) hy, rfl⟩

theorem long_nonce (A : Mat) {L : Limits} (hL : L.e ≤ 800000) (b : Fin 11) :
    ∃ y : Pair, Inside (image A y) ∧ (L.at b : ℤ) ^ 2 < squares y.1 (error A y) b := by
  simp only [Limits.at, squares]
  split_ifs with hb
  · refine ⟨(fun _ => L.y + 1, centred (-A.app (modq fun _ => L.y + 1))), fun t => ?_, ?_⟩
    · rw [image, modq_centred, add_neg_cancel]; exact (by decide : (0 : Fq) ≠ -1)
    · dsimp only
      rw [sum_const, card_half b hb, nsmul_eq_mul]; push_cast; nlinarith [Int.natCast_nonneg L.y]
  · have e (t) : image A (0, fun _ => 20460) t = (20460 : ℕ) := by rw [image, modq_zero, app_zero, zero_add]; rfl
    refine ⟨(0, fun _ => 20460), fun t => by rw [e]; decide, ?_⟩
    have v (t) : error A (0, fun _ => 20460) t = 20460 := by
      rw [error, centred, modq_zero, app_zero, sub_zero, summed, JointTest.cells, e]; decide +kernel
    have : (L.e : ℤ) ≤ 800000 := by exact_mod_cast hL
    simp only [v, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; nlinarith [Int.natCast_nonneg L.e]

/-- The chance in `Short` is not zero: under its premises each of the eleven bounds is missed by a nonce that an honest signer can draw. -/
theorem each_missed {L : Limits} (hL : (Γ.row, L) ∈ limits) (g : Scores.Good Γ C h κ k) (A) (i) (hi : i ∈ (test Γ C h some n m).crew A) (w)
    (b : Fin 11) : ((test Γ C h some n m).draw κ k A i w).toOuterMeasure {x | (L.at b : ℤ) ^ 2 < squares x.2.1 (error k.1.2 x.2) b} ≠ 0 := by
  obtain ⟨y, hy, l⟩ := long_nonce k.1.2 ((show ∀ x ∈ limits, x.2.e ≤ 800000 by decide) _ hL) b
  obtain ⟨x, hx, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 (draw_ne (limit_facts _ hL).1 g A i hi w hy)
  exact event_ne_zero_iff.2 ⟨x, l, hx⟩

/-- The squares of 1,280 Gaussian values rarely sum to under seven eighths of their mean. -/
theorem low_tail {s T : ℝ} (hs : 3 ≤ s) (hT : T ≤ 1120 * s ^ 2) :
    mean (each (5 * 256) fun _ => gauss s) (fun x => ind (∑ i, (x i : ℝ) ^ 2 ≤ T)) ≤ .ofReal 0.005 := by
  have s0 : 0 < s := by linarith
  have r0 : (0 : ℝ) < √(7 / 8) := by positivity
  have r1 : (2 / 3 : ℝ) ≤ √(7 / 8) := le_sqrt_of_sq_le (by norm_num)
  have d : delta (s * √(7 / 8)) ≤ 2⁻¹ ^ 112 :=
    (delta_antitone two_pos (by nlinarith)).trans (delta_two_le.trans (Glaze.Proof.two_rpow_le 112 (by norm_num)))
  have one : mean (gauss s) (fun x => .ofReal (exp (-(1 / (14 * s ^ 2)) * (x : ℝ) ^ 2))) ≤ .ofReal (√(7 / 8) * (1 + 2⁻¹ ^ 112)) := by
    rw [mean_exp_eq s0.ne' (mul_pos s0 r0).ne' 0 0 0 _ fun x => by rw [mul_pow, sq_sqrt (by norm_num)]; field_simp; ring, exp_zero, one_mul,
      theta_zero_eq s0, theta_zero_eq (mul_pos s0 r0)]
    have := delta_nonneg s
    refine ENNReal.ofReal_le_ofReal ((div_le_iff₀ (by positivity)).2 ?_)
    calc _ ≤ s * √(7 / 8) * √(2 * π) * (1 + 2⁻¹ ^ 112) := by gcongr
      _ = √(7 / 8) * (1 + 2⁻¹ ^ 112) * (s * √(2 * π) * 1) := by ring
      _ ≤ _ := by gcongr; linarith
  have p (x : Fin (5 * 256) → ℤ) : ENNReal.ofReal (exp (1 / (14 * s ^ 2) * -∑ i, (x i : ℝ) ^ 2)) =
      ∏ i, .ofReal (exp (-(1 / (14 * s ^ 2)) * (x i : ℝ) ^ 2)) := by
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ => (exp_pos _).le, ← exp_sum, ← mul_sum, mul_neg, neg_mul]
  have k0 : (0 : ℝ) < (√(7 / 8) * (1 + 2⁻¹ ^ 112)) ^ (2 * 640) := by positivity
  have c := chernoff (each (5 * 256) fun _ => gauss s) (fun x => -∑ i, (x i : ℝ) ^ 2) (l := 1 / (14 * s ^ 2)) (T := -T)
    (K := log ((√(7 / 8) * (1 + 2⁻¹ ^ 112)) ^ (2 * 640))) (by positivity) (by
      simp only [p]
      rw [mean_each_prod (fun _ => gauss s) fun _ x => .ofReal (exp (-(1 / (14 * s ^ 2)) * (x : ℝ) ^ 2)), exp_log k0,
        ENNReal.ofReal_pow (by positivity)]
      exact (prod_le_prod' fun i _ => one).trans_eq (by rw [prod_const, card_univ, Fintype.card_fin]))
  simp only [neg_le_neg_iff] at c
  refine c.trans (ENNReal.ofReal_le_ofReal ?_)
  have e : exp (-(1 / (14 * s ^ 2) * -T)) ≤ (2.7182818286 ^ 1) ^ 80 := by
    refine (exp_le_exp.2 (show _ ≤ ((80 : ℕ) : ℝ) * 1 from ?_)).trans ?_
    · rw [mul_neg, neg_neg, one_div, inv_mul_le_iff₀ (by positivity)]; push_cast; linarith
    · rw [exp_nat_mul, pow_one]; exact pow_le_pow_left₀ (exp_pos _).le exp_one_lt_d9.le _
  rw [sub_eq_add_neg, exp_add, exp_log k0, pow_mul, mul_pow, sq_sqrt (by norm_num), show 640 = 8 * 80 by norm_num, pow_mul]
  refine (mul_le_mul_of_nonneg_left e (by positivity)).trans ?_
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) (show _ ≤ (0.9341 : ℝ) by norm_num) 80).trans (by norm_num)

/-- Control: with the bound on the halves of `y` cut to 45% of its value, an honest nonce misses a bound with a chance of at least 99%. -/
theorem narrow_missed {L L' : Limits} (hL : (Γ.row, L) ∈ limits) (cut : 20 * L'.y ≤ 9 * L.y) (g : Scores.Good Γ C h κ k) (A) (i)
    (hi : i ∈ (test Γ C h some n m).crew A) (w) : .ofReal 0.99 ≤
    ((test Γ C h some n m).draw κ k A i w).toOuterMeasure {x | ∃ b, (L'.at b : ℤ) ^ 2 < squares x.2.1 (error k.1.2 x.2) b} := by
  have hr := (limit_facts _ hL).1
  obtain ⟨a, -⟩ := Scores.Proof.variances_ge hr
  have f := (Nat.cast_le (α := ℝ)).2
    ((show ∀ x ∈ limits, 2025 * x.2.y ^ 2 ≤ 1120000 * (x.1.dev1 ^ 2 / x.1.active + 256) by decide +kernel) _ hL)
  have c := (Nat.cast_le (α := ℝ)).2 cut
  have T : 10 * (L'.y : ℝ) ^ 2 ≤ 1120 * √((variances Γ.row).1 + 256) ^ 2 := by
    rw [sq_sqrt (by linarith), variances]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow L.y, Nat.cast_ofNat] at f c ⊢
    nlinarith [Nat.cast_nonneg (α := ℝ) L'.y]
  have e := (draw_le hr g A i hi w).mean_le fun y => ind (∑ t, (y.1 t : ℝ) ^ 2 ≤ 10 * (L'.y : ℝ) ^ 2)
  rw [mean_gauss₂, mean_map] at e
  simp only [mean_const] at e
  have e := e.trans (mul_le_mul_right (low_tail (le_sqrt_of_sq_le (by linarith)) T) _)
  rw [← mean_ind]
  refine (ENNReal.add_le_add_iff_right (a := .ofReal 1.003 * .ofReal 0.005) (by finiteness)).1 (le_trans ?_
    ((mean_ind_add_not _ _).ge.trans (add_le_add_right ((mean_ind_mono _ fun x _ no => ?_).trans e) _)))
  · rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    exact ENNReal.ofReal_le_one.2 (by norm_num)
  · push Not at no
    have s : ∑ t, x.2.1 t ^ 2 ≤ ∑ _b : Fin 10, (L'.y : ℤ) ^ 2 := by
      rw [← sum_fiberwise univ fun t : Fin (5 * 256) => (⟨t.val / 128, by omega⟩ : Fin 10)]
      refine sum_le_sum fun b _ => ?_
      simpa only [Limits.at, squares, Fin.val_castSucc, b.2, if_true, Fin.ext_iff] using no b.castSucc
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at s
    exact_mod_cast s

end Pingo.Robust.Witness.Short
