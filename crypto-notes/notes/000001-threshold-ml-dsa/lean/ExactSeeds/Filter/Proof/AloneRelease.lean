import ExactSeeds.Filter.Proof.AloneGame
import ExactSeeds.Filter.Proof.Release
/-! # Releases and sizes, with the hole in the nonce alone -/
noncomputable section
namespace ExactSeeds.Filter.Alone.Proof
open Classical Finset ExactSeeds.Proof Filter.Proof
open Common hiding law
open Common.Regularity (fine)
open Online (Setting Log Band)
open ExactSeeds.Proof.One (Draw lowPart cuts shiftW shiftY sigOn KeyGood)
open LowerBounds.Exact (law Plain fixedHash cAt muOf law_bind law_pure law_map law_sample law_sample_bind)
open scoped BigOperators ENNReal
attribute [local irreducible] Banded doubt sampleInBall scale leakW leakY
variable (H : Bytes → Out) (S : Setting) (A : Mat) {s : Pair} (mu : Bytes) (named : Named S.f) {ρ : Row}

theorem sig_plain (k1 : size s.1 ≤ 4) (k2 : size s.2 ≤ 4) {y : Vec 5 ℤ} (hy : ∀ i, -524287 ≤ y i ∧ y i ≤ 524288) (m : Gate) :
    (keyView H S named A s mu ((y, A.app (modq y)), m)).1.sig = if S.σ.Over (leakW (A.app (modq y)) 0) (leakY y 0) then none else passValue H A s mu y := by
  have hx := exact H S.σ 0 A s mu y 0 k1 k2 hy fun _ => ⟨le_rfl, le_rfl⟩
  rw [pass_value, ← apply_ite pure] at hx
  refine Eq.trans ?_ (Prog.ret.inj hx)
  have rel (p : AllPass (leakW (A.app (modq y)) (shiftW H s mu (tops (A.app (modq y)))))) := countRule 0 (tops (A.app (modq y)))
    (scale (cAt H mu (tops (A.app (modq y)))) (low (image A s))) _ 0 (One.lowPart_range lowTest (abs_shift _ k2) p) (fun _ => ⟨le_rfl, le_rfl⟩)
      fun k => Common.Regularity.abs_scale_low _ _ k
  by_cases c : S.σ.low.Clear (leakW (A.app (modq y)) (shiftW H s mu (tops (A.app (modq y)))))
  · rw [keyView, viewOn, if_pos c]
    exact sig_viewOn.trans (if_congr ⟨fun ⟨p, q, f⟩ => ⟨c, q, (rel p).2 f⟩, fun ⟨p, q, f⟩ => ⟨p.2, q, (rel p.2).1 f⟩⟩ rfl rfl)
  · rw [keyView, viewOn, if_neg c]
    exact (if_neg fun d => c d.1).symm
theorem plays : Plays := fun S ρ hand see fib msg named => by
  have nx {φ y o n l} (k : Option Piece → Driver S (Option Sig)) : Detach.val (step S ρ hand ⟨fun y m n => law (see y m n), fib⟩) φ (.ask (.inr (.next 0)) k)
      ⟨[(y, .shown msg o n)], l⟩ = Detach.val (step S ρ hand ⟨fun y m n => law (see y m n), fib⟩) φ (k (o.piece n))
        ((o.piece n).elim ⟨[(y, .shown msg o n)], l⟩ fun p => ⟨[(y, .shown msg o (n + 1))], lines msg p ++ l⟩) := by
    rw [Detach.val_ask, step_act S ρ _ _ rfl rfl rfl, act, PMF.pure_map, mean_pure]
    cases o.piece n <;> rfl
  rw [law_map, Detach.law_serve]
  simp only [host_law]
  refine ext_mean fun g => ?_
  rw [mean_map, mean_bind]
  change Detach.val _ (fun r : Option Sig × State => g r.1) (.ask (Sum.inr (Ask.attempt none)) _ : Driver S _) _ = _
  rw [Detach.val_ask, step_new, made_short, mean_map]
  refine congrArg _ (funext fun y => ?_)
  change Detach.val _ _ (.ask (Sum.inr (Ask.top 0 msg named)) _ : Driver S _) _ = _
  rw [Detach.val_ask, step_top (y := y) _ _ _ _ rfl, mean_map, law_map, mean_map]
  refine congrArg _ (funext fun ⟨⟨t, o⟩, marks⟩ => ?_)
  change Detach.val _ _ (.ask (Sum.inr (Ask.low 0)) _ : Driver S _) _ = _
  rw [Detach.val_ask, step_act S ρ _ _ rfl rfl rfl, act, PMF.pure_map, mean_pure]
  rcases o with _ | _ | _ <;> exact (nx _).trans ((nx _).trans ((nx _).trans (Detach.val_ret ..)))
variable {S} in
theorem lost_le (F : Fit S ρ) (k1 : size s.1 ≤ 4) (k2 : size s.2 ≤ 4) : odds (fun z => (AllPass (leakW z.2 (shiftW H s mu (tops z.2))) ∧
    AllPass (leakY z.1 (shiftY H s mu (tops z.2)))) ∧ ¬ (Stays S.σ ρ z ∧ ¬ S.σ.Over (leakW z.2 0) (leakY z.1 0))) ≤
      a0 * (S.σ.delta + 𝔼 a, (XW S.σ ρ s (cAt H mu a) + XY S.σ ρ s (cAt H mu a))) := by
  have d1 := rate_nonneg S.σ.low (r := 631 / 523383) (by norm_num) (by norm_num)
  have d2 := rate_nonneg S.σ.kept (r := 631 / 1048183) (by norm_num) (by norm_num)
  have d3 := rate_nonneg S.σ.fresh (r := 631 / 1048183) (by norm_num) (by norm_num)
  have dl := F.delta
  rw [odds_cells fun a z => (AllPass (leakW z.2 (shiftW H s mu a)) ∧ AllPass (leakY z.1 (shiftY H s mu a))) ∧
    ¬ (Stays S.σ ρ z ∧ ¬ S.σ.Over (leakW z.2 0) (leakY z.1 0)), ← expect_const (s := univ) (univ_nonempty (α := Tops)) S.σ.delta, ← expect_add_distrib,
    expect_eq_sum_div_card, card_univ, card_tops, a0, ← sixteen, mul_div_assoc', mul_assoc _ (_ ^ 1536), mul_assoc (16 ^ 1536),
    mul_div_cancel_left₀ _ (pow_pos (by norm_num) _).ne', mul_sum]
  refine sum_le_sum fun a _ => ?_
  have hW (k) : |shiftW H s mu a k| ≤ 196 := abs_shift _ k2 k
  have hY (k) : |shiftY H s mu a k| ≤ 196 := abs_shift _ k1 k
  have sp := pr_split middleDraw (fun z => (tops z.2 = a ∧ AllPass (leakW z.2 (shiftW H s mu a))) ∧ AllPass (leakY z.1 (shiftY H s mu a)))
    fun z => Stays S.σ ρ z ∧ ¬ S.σ.Over (leakW z.2 0) (leakY z.1 0)
  rw [show pr middleDraw _ = _ from odds_both (fun w => tops w = a ∧ AllPass (leakW w (shiftW H s mu a))) fun y => AllPass (leakY y (shiftY H s mu a)),
    cell_pass a hW, part_pass hY, pow_five, pr_congr _ (E' := fun z => (tops z.2 = a ∧ AllPass (leakW z.2 (shiftW H s mu a)) ∧ ¬ S.σ.low.Over (near (leakW z.2 0))) ∧
      (∀ i, ¬ HoleY ρ.r (z.1 i)) ∧ S.σ.ClearY (leakY z.1 (shiftY H s mu a))) fun z _ => ?_,
    show pr middleDraw _ = _ from odds_both (fun w => tops w = a ∧ AllPass (leakW w (shiftW H s mu a)) ∧ ¬ S.σ.low.Over (near (leakW w 0)))
      fun y => (∀ i, ¬ HoleY ρ.r (y i)) ∧ S.σ.ClearY (leakY y (shiftY H s mu a))] at sp
  · have u : (_ : ℝ) * (1 - 0) ≤ _ := ((congrArg _ (sub_zero (1 : ℝ))).trans ((mul_one _).trans (cell_clear S.σ.low a hW).symm)).le
    have v := nonce_passes F.base hY
    rw [aY, odds_nonce _ F.radius, stays_eq _ F.radius, mul_div_mul_left _ _ (kW_pos F.base).ne', mul_div_cancel₀ _ (kY_pos F.base).ne'] at v
    rw [Slots.delta] at dl
    refine ((pr_congr _ fun z _ => ?_).trans (eq_sub_of_add_eq' sp.symm)).trans_le ((product_gap (pow_nonneg (by norm_num [q]) _) (pow_nonneg (by norm_num) _) d1
      ⟨d2, by linarith only [dl, d1, d3]⟩ ⟨d3, by linarith only [dl, d1, d2]⟩ le_rfl (XY_nonneg F.delta ρ s _) u ?_ v ?_).trans_eq ?_)
    · exact ⟨fun ⟨a, ⟨b, c⟩, d⟩ => ⟨⟨⟨a, b⟩, c⟩, d⟩, fun ⟨⟨⟨a, b⟩, c⟩, d⟩ => ⟨a, ⟨b, c⟩, d⟩⟩
    · exact (pr_mono _ fun _ _ h => ⟨h.1, h.2.1⟩).trans_eq (cell_pass a hW)
    · exact (pr_mono _ fun _ _ h => clearY_pass h.2).trans_eq (part_pass hY)
    · rw [XW, if_neg (by simp [F.alone])]; rfl
  · rw [over_shift S.σ _ _ 0 (shiftW H s mu a) 0 (shiftY H s mu a)]
    have cl := One.clear_iff S.σ (leakW z.2 (shiftW H s mu a)) (leakY z.1 (shiftY H s mu a))
    exact ⟨fun ⟨⟨⟨t, p⟩, q⟩, k, o⟩ => ⟨⟨t, p, near_leakW _ _ 0 ▸ (cl.2 ⟨⟨p, q⟩, o⟩).1.1⟩, k.1, (cl.2 ⟨⟨p, q⟩, o⟩).2⟩, fun ⟨⟨t, p, k⟩, h, c⟩ =>
      ⟨⟨⟨t, p⟩, clearY_pass c⟩, (stays_iff F).2 h, (cl.1 ⟨⟨near_leakW _ 0 _ ▸ k, p⟩, c⟩).2⟩⟩
theorem release : Release := fun H S A s named => by
  refine ⟨fun mu y k1 k2 hy => ?_, fun ρ Λ δ' m F typ hs => ?_⟩
  · rw [law_map, law_plain, PMF.map_comp, pass_value, law_pure]
    simp only [Function.comp_def, sig_plain H S A mu named k1 k2 hy]
    split_ifs <;> exact PMF.map_const _ _
  obtain ⟨k1, k2⟩ := passes_short hs
  have ty := (typ s hs m).2
  generalize List.ofFn m = mu at ty ⊢
  obtain ⟨bad, hb⟩ : ∃ bad : Vec 5 ℤ → Prop, ∀ y, bad y ↔ ¬ (Stays S.σ ρ (y, A.app (modq y)) ∧ ¬ S.σ.Over (leakW (A.app (modq y)) 0) (leakY y 0)) :=
    ⟨_, fun _ => Iff.rfl⟩
  have lost : (mean (nonce 5) fun y => ind (bad y ∧ passValue H A s mu y ≠ none)).toReal ≤ a0 * (S.σ.delta + δ') + wide S.B A := by
    have up := (lost_le H mu F k1 k2).trans (mul_le_mul_of_nonneg_left (add_le_add_right ty _) a0_pos.le)
    have w := (One.mean_wide A (B := S.B) (D := fun _ _ => ∅) (fun _ _ => Nat.zero_le _) (fun z _ => ind ((AllPass (leakW z.2 (shiftW H s mu (tops z.2))) ∧
      AllPass (leakY z.1 (shiftY H s mu (tops z.2)))) ∧ ¬ (Stays S.σ ρ z ∧ ¬ S.σ.Over (leakW z.2 0) (leakY z.1 0)))) (fun _ _ => ind_le_one _)
      fun x m x' m' h => by
        rw [One.tops_of_finer h, One.leakW_of_finer h, One.leakY_of_finer h, One.leakW_of_finer h 0, One.leakY_of_finer h 0,
          propext ⟨stays_of_finer F.radius h, stays_of_finer F.radius h.symm⟩]).1
    simp only [mean_const] at w
    have b0 := (pr_nonneg _ _).trans up
    refine ENNReal.toReal_le_of_le_ofReal (add_nonneg b0 (Terms.wide_nonneg _ _)) ?_
    rw [ENNReal.ofReal_add b0 (Terms.wide_nonneg _ _)]
    refine le_trans ?_ (w.trans (add_le_add_left ((ofReal_pr _ _).ge.trans (ENNReal.ofReal_le_ofReal up)) _))
    rw [realDraw, mean_map']
    exact mean_ind_mono _ fun y hy ⟨b, c⟩ => ⟨pass_clear H A s mu exact k1 k2 (nonce_range hy) c, (hb y).1 b⟩
  refine le_trans ?_ lost
  rw [Further.chance, law_stock H A s mu split]
  by_cases z : ((nonce 5).map fun y => if bad y then none else passValue H A s mu y).toOuterMeasure {x | x ≠ none} = 0
  · refine (mul_le_of_le_one_right ENNReal.toReal_nonneg (statDist_le_one _ _)).trans (ENNReal.toReal_mono (mean_ind_ne_top _ _) ?_)
    rw [← mean_ind, mean_map, mean_ind_eq_zero] at z
    rw [← mean_ind, mean_map]
    exact mean_ind_mono _ fun y hy c => ⟨by_contra fun n => z y hy (by rwa [if_neg n]), c⟩
  rw [given_eq (k := mean (realDraw A) fun z => ind (Stays S.σ ρ z)) (fun σ => ?_) z]
  · exact given_drop _ _ _
  rw [show ((short ρ.r 5).bind fun y => law ((·.1.sig) <$> plain (fixedHash H) S A s mu named y)) = (realView H S ρ A s mu named).map (·.1.sig) by
      simp only [realView, law_map, PMF.map_bind],
    ← mean_ind_eq, ← mean_ind_eq (PMF.map _ _), mean_map, mean_map, mean.eq_1 (realView ..), ← ENNReal.tsum_mul_left]
  simp only [← mul_assoc, real_scaled H A s mu named F, mul_comm (mass ..)]
  rw [tsum_mass _ _ _ fun v : Sight => ind (v.1.sig = some σ), mean_gated, realDraw, mean_map']
  refine mean_congr _ fun y hy => ?_
  by_cases k : Stays S.σ ρ (y, A.app (modq y))
  · simp only [sig_plain H S A mu named k1 k2 (nonce_range hy), ind_true, one_mul, mean_const, hb, k, true_and, not_not]
  · simp only [ind_false, zero_mul, mean_const, hb, k, false_and, not_false_eq_true, if_true, reduceCtorEq]

theorem sizes : Sizes := by
  have d := delta_between.2
  have d0 := designDelta.1
  have a := a0_lt.le
  have neg (m n : ℕ) {z : ℝ} (h0 : 0 < z) (h : z ^ 10 ≤ 2 ^ n) : (2 : ℝ) ^ (-((m : ℝ) + n / 10)) ≤ (2 ^ m * z)⁻¹ := by
    rw [Real.rpow_neg zero_le_two]; exact inv_anti₀ (by positivity) (le_two_rpow m h0.le h)
  have p1 := neg 70 2 (z := 1.1486) (by norm_num) (by norm_num)
  have p2 := neg 65 8 (z := 1.741) (by norm_num) (by norm_num)
  have p3 := neg 71 3 (z := 1.2311) (by norm_num) (by norm_num)
  have p4 := neg 66 7 (z := 1.6245) (by norm_num) (by norm_num)
  norm_num only [Nat.cast_ofNat] at p1 p2 p3 p4
  refine ⟨?_, ?_, fun f carry ρ Q L hf hr hQ hL => ?_, ?_⟩
  · exact le_trans (add_le_add_left (mul_le_mul a (add_le_add d (le_trans (le_of_eq (by norm_num)) p1)) (by positivity) (by norm_num)) _) (by norm_num)
  · exact le_trans (add_le_add_left (mul_le_mul a (add_le_add d (le_trans (le_of_eq (by norm_num)) p2)) (by positivity) (by norm_num)) _) (by norm_num)
  · have q : (Q : ℝ) ≤ 22 * 2 ^ 64 := by exact_mod_cast hQ
    have hw := meanWide ((f + 1) * 1023) (by omega)
    have hfine := mean_fine_le
    have tm : 𝔼 A, term ⟨design, f, carry⟩ ρ A ≤ 3 / 2 ^ 250 + 9 / 2 ^ 220 + 2 / 2 ^ 191 := by
      have hk := meanKept ρ.r (by omega)
      have e (A) : term ⟨design, f, carry⟩ ρ A = 3 * fine A + 9 * wide ((f + 1) * 1023) A + (if carry then 2 else 0) * keptShort ρ.r A := by
        show _ + _ + (if carry = true then _ else _) = _
        split_ifs <;> simp only [Setting.B] <;> ring
      have : (0 : ℝ) ≤ 2 / 2 ^ 191 := by positivity
      simp only [e, expect_add_distrib, ← mul_expect]
      split_ifs <;> linarith
    have gm : 𝔼 A, guess ⟨design, f, carry⟩ L A ≤ 2 / 2 ^ 250 + 2 / 2 ^ 220 := by
      have hl : ((L : ℝ) + 1) / 2 ^ 3600 ≤ 1 / 2 ^ 250 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        calc ((L : ℝ) + 1) * 2 ^ 250 ≤ 2 ^ 64 * 2 ^ 250 := by gcongr; exact_mod_cast hL
          _ = 2 ^ 314 := by rw [← pow_add]
          _ ≤ 2 ^ 3600 := pow_le_pow_right₀ one_le_two (by norm_num)
      simp only [guess, Setting.B, expect_add_distrib, ← mul_expect, expect_const univ_nonempty]
      generalize ((L : ℝ) + 1) / 2 ^ 3600 = g at hl
      linarith
    have ex {u z : ℝ} (h : u ≤ z) (h0 : 0 ≤ u) : Real.exp (Q * u) ≤ Real.exp (22 * 2 ^ 64 * z) := Real.exp_le_exp.2 (mul_le_mul q h h0 (by norm_num))
    refine ⟨?_, (ex (le_trans (le_of_eq (by norm_num)) p3) (by positivity)).trans ?_, (ex (le_trans (le_of_eq (by norm_num)) p4) (by positivity)).trans ?_,
      (ExactSeeds.Proof.middle_le Q _ q (by positivity) tm).trans (by norm_num), (ExactSeeds.Proof.middle_le Q _ q (by positivity) gm).trans (by norm_num)⟩
    · refine le_trans (pow_le_pow_left₀ (zero_le_one.trans (one_le_theta _)) ((add_comm _ _).trans_le (Real.add_one_le_exp _)) Q) ?_
      rw [← Real.exp_nat_mul]
      exact (ex (div_le_div_of_nonneg_right d zero_le_two) (div_nonneg d0 zero_le_two)).trans (exp_le_of (by norm_num) (by norm_num) (by norm_num))
    · rw [Real.rpow_def_of_pos two_pos, Real.exp_le_exp]
      exact le_trans (by norm_num) (mul_le_mul_of_nonneg_right Real.log_two_gt_d9.le (by norm_num))
    · rw [← Real.exp_log (pow_pos two_pos 5), Real.exp_le_exp, Real.log_pow]
      exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (by norm_num))
  · rw [← Real.exp_log (pow_pos two_pos 128), Real.exp_le_exp, Real.log_pow, ← Real.rpow_natCast 2 74, ← Real.rpow_add two_pos]
    refine le_trans ((mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg _)).trans (by norm_num : _ ≤ (2 : ℝ) ^ 7)) ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
end ExactSeeds.Filter.Alone.Proof
