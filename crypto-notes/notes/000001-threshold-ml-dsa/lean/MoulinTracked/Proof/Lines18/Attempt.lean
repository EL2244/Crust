import MoulinTracked.Proof.Game.Step
import MoulinTracked.Proof.Signs.StepLem
import Moulin.Proof.Renyi.AdStepH2

open Finset

namespace MoulinTracked.Proof.Closing

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad Moulin.Proof.Renyi.Ad.StepP Moulin.Proof.Renyi.Ad.StepLP

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J] {V : Type} {Y : Layout ι J}

noncomputable def low18 : StepC :=
  ⟨(1158983 / 500000000 : ℝ), (3521 / 1250 : ℝ), (1004277 / 1000000 : ℝ), (1137 / 100000000000000 : ℝ), (2749 / 1000000000000000000000000 : ℝ), (72009 / 100000000000000000000000000 : ℝ),
    (2977 / 1000000000000000 : ℝ), (1927 / 625 : ℝ), (7903 / 100 : ℝ),
    (7257 / 421249166674228746791672110734681729275580381602196445017243910144 : ℝ), (123365 / 664613997892457936451903530140172288 : ℝ)⟩

set_option maxHeartbeats 1600000 in
theorem low18_ok {ρ bb Smax cap : ℝ} {A : Acts Y V} (hρ : 0 < ρ) (hρ2 : ρ ^ 2 = (165 / 166 : ℝ))
    (hbb : 0 < bb) (hbm : bb ≤ (6000003 / 125000000 : ℝ)) (h9 : (1799999 / 200000 : ℝ) * bb ≤ Smax) (hcap : (16799991 / 1000000 : ℝ) * bb ≤ cap)
    (hG : Gate ρ bb Smax cap (369 / 500) (989 / 1000) (1 / 2 ^ 41) A) :
    StepOK ρ Smax cap (369 / 500) (1 / 2 ^ 41) A low18 := by
  have hρ1 : ρ < 1 := by nlinarith
  have hC : NumH.C bb := ⟨hbb, by nlinarith⟩
  have hGx : ∀ x : ℝ, 0 < x → x ≤ 369 / 500 → x * Real.exp ((1799999 / 200000 : ℝ) * bb) ≤ 989 / 1000 → NumH.G x bb := by
    intro x h0 h1 h2
    refine ⟨h0, h1, ?_⟩
    have m := margin (a := (1799999 / 200000 : ℝ) * bb) (b := 9 * bb) (by nlinarith)
    have p := Real.exp_pos (9 * bb)
    have p' := Real.exp_pos ((1799999 / 200000 : ℝ) * bb)
    nlinarith [mul_le_mul_of_nonneg_left m h0.le]
  have hEp := epsi_B (τ0 := (1794569 / 200000 : ℝ)) (s1 := (2407263 / 50000000 : ℝ)) (m := 57) (y := (265437 / 500000 : ℝ)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hEs := epsiSq_B (τ0 := (1794569 / 200000 : ℝ)) (s1 := (2407263 / 50000000 : ℝ)) (m := 57) (y := (49437 / 500000 : ℝ)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hPt := pt_B (z0 := (2090673 / 125000 : ℝ)) (m := 201) (y := (546651 / 1000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have hb2 : bb ^ 2 ≤ (6000003 / 125000000 : ℝ) ^ 2 := pow_le_pow_left₀ hbb.le hbm 2
  refine stepOK_gen (κ := (1799999 / 200000 : ℝ)) (Aρ := (166 / 165 : ℝ)) (τ0 := (1794569 / 200000 : ℝ)) (s1 := (2407263 / 50000000 : ℝ))
    (z0 := (2090673 / 125000 : ℝ)) (ccap := (16799991 / 1000000 : ℝ)) (kc := 9 / 2) (k1 := (5 : ℝ)) (kK := (99 / 20 : ℝ))
    (Γ := (922 / 10000 : ℝ)) (q := (7536 / 10000 : ℝ)) (q2 := (808541 / 1000000 : ℝ)) (r := (8692 / 10000 : ℝ)) (e1 := 1 / 2 ^ 30)
    (e2 := 1 / 2 ^ 30) (N := 40) low18 hρ hρ1 (by rw [hρ2]; norm_num) hbb (by norm_num) hG h9 hcap (by norm_num)
    (by norm_num) (by norm_num)
    (fun x h0 h1 h2 => NumH.gam_b hC (hGx x h0 h1 h2))
    (fun x h0 h1 h2 => by
      have := NumH.q_b hC (hGx x h0 h1 h2)
      convert this using 4; norm_num)
    (fun x h0 h1 _ => q2_of h0 h1 hbb hbm (by norm_num) (by norm_num) (by norm_num) (by norm_num [P5]))
    (fun x h0 h1 h2 => NumH.r_b hC (hGx x h0 h1 h2))
    ?_ (by norm_num [low18]) (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num [low18])
    (le_trans (mul_le_mul_of_nonneg_left hEs (sq_nonneg _)) (by norm_num [low18, EpsiSqB, ExpB])) (by norm_num [low18])
    (le_trans (mul_le_mul_of_nonneg_left hEp (by norm_num)) (by norm_num [low18, EpsiB, ExpB]))
    (by norm_num [low18]) (by norm_num [low18]) (by norm_num) ?_
    (c1_of (mC := 43) (yC := (35603 / 62500 : ℝ)) (by norm_num) (by norm_num) le_rfl (by norm_num) hEp (by norm_num) (by norm_num)
      (by norm_num [low18, EpsiB, ExpB]))
    (c2_of (mC2 := 29) (yC2 := (17469 / 200000 : ℝ)) (by norm_num) le_rfl (by norm_num) (by norm_num) hEs (by norm_num) (by norm_num)
      (by norm_num [low18, EpsiSqB, ExpB]))
    (by norm_num [low18]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (m1r_of (mR := 18) (yR := (221 / 10000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [low18, ExpB]))
    (m2r_of (mR2 := 0) (yR2 := (693 / 4000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [low18, ExpB]))
    (by norm_num) (zc_of hbb hbm (by norm_num) (by norm_num)) (by linarith)
    (le_trans (mul_le_mul_of_nonneg_left hPt (by norm_num)) (by norm_num [low18, PtB, ExpB]))
    (le_trans (mul_le_mul_of_nonneg_left hPt (by norm_num)) (by norm_num [low18, PtB, ExpB])) (by norm_num [low18])
  · show (166 / 165 : ℝ) * bb ^ 2 ≤ (1158983 / 500000000 : ℝ)
    linarith
  · linarith
  · linarith

noncomputable def high18 : StepC :=
  ⟨(29992307 / 10000000000 : ℝ), (22423 / 12500 : ℝ), (10037337 / 10000000 : ℝ), (1353 / 100000000000000 : ℝ), (3219 / 1000000000000000000000000 : ℝ), (84337 / 100000000000000000000000000 : ℝ),
    (3543 / 1000000000000000 : ℝ), (20141 / 10000 : ℝ), (809 / 10 : ℝ),
    (30653 / 1684996666696914987166688442938726917102321526408785780068975640576 : ℝ), (63385 / 332306998946228968225951765070086144 : ℝ)⟩
noncomputable def high18' : StepC :=
  ⟨(29992307 / 10000000000 : ℝ), (3521 / 1250 : ℝ), (10037337 / 10000000 : ℝ), (1353 / 100000000000000 : ℝ), (3219 / 1000000000000000000000000 : ℝ), (84337 / 100000000000000000000000000 : ℝ),
    (3543 / 1000000000000000 : ℝ), (20141 / 10000 : ℝ), (809 / 10 : ℝ),
    (30653 / 1684996666696914987166688442938726917102321526408785780068975640576 : ℝ), (63385 / 332306998946228968225951765070086144 : ℝ)⟩

set_option maxHeartbeats 1600000 in
theorem high18_ok {ρ bb Smax cap : ℝ} {A : Acts Y V} (hρ : 0 < ρ) (hρ2 : ρ ^ 2 = (165 / 166 : ℝ))
    (hb1 : (6000003 / 125000000 : ℝ) ≤ bb) (hbm : bb ≤ (546000273 / 10000000000 : ℝ)) (h9 : (1799999 / 200000 : ℝ) * bb ≤ Smax) (hcap : (16799991 / 1000000 : ℝ) * bb ≤ cap)
    (hG : Gate ρ bb Smax cap (369 / 500) (989 / 1000) (1 / 2 ^ 41) A) :
    StepOK ρ Smax cap (369 / 500) (1 / 2 ^ 41) A high18 := by
  have hρ1 : ρ < 1 := by nlinarith
  have hbb : 0 < bb := lt_of_lt_of_le (by norm_num) hb1
  have key : ∀ x : ℝ, 0 < x → x * Real.exp ((1799999 / 200000 : ℝ) * bb) ≤ 989 / 1000 →
      x * ((308067 / 200000 : ℝ) * (1 + (1799999 / 200000 : ℝ) * (bb - (6000003 / 125000000 : ℝ)))) ≤ 989 / 1000 := fun x h0 h2 =>
    (mul_le_mul_of_nonneg_left (exp_ge (by norm_num) (by norm_num) hb1
      (by norm_num [sum_range_succ, Nat.factorial])) h0.le).trans h2
  have gu : ∀ x : ℝ, 0 < x → x * Real.exp ((1799999 / 200000 : ℝ) * bb) ≤ 989 / 1000 → x ≤ (642069 / 1000000 : ℝ) := fun x h0 h2 => by
    have := key x h0 h2
    nlinarith [mul_nonneg h0.le (sub_nonneg.2 hb1)]
  have hEp := epsi_B (τ0 := (1794569 / 200000 : ℝ)) (s1 := (1369131 / 25000000 : ℝ)) (m := 57) (y := (501259 / 1000000 : ℝ)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hEs := epsiSq_B (τ0 := (1794569 / 200000 : ℝ)) (s1 := (1369131 / 25000000 : ℝ)) (m := 57) (y := (9859 / 1000000 : ℝ)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hPt := pt_B (z0 := (8361047 / 500000 : ℝ)) (m := 201) (y := (49163 / 100000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have hb2 : bb ^ 2 ≤ (546000273 / 10000000000 : ℝ) ^ 2 := pow_le_pow_left₀ hbb.le hbm 2
  refine StepOK.odds (c := high18') ?_ fun j a => ?_
  rotate_left
  · have h1 := gu _ (hG.g_pos j a) (le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h9) (hG.g_pos j a).le) (hG.c_le j a))
    rw [div_le_iff₀ (by linarith)]
    linarith
  refine stepOK_gen (κ := (1799999 / 200000 : ℝ)) (Aρ := (166 / 165 : ℝ)) (τ0 := (1794569 / 200000 : ℝ)) (s1 := (1369131 / 25000000 : ℝ))
    (z0 := (8361047 / 500000 : ℝ)) (ccap := (16799991 / 1000000 : ℝ)) (kc := 9 / 2) (k1 := (21 / 5 : ℝ)) (kK := (2079 / 500 : ℝ))
    (Γ := (10763 / 125000 : ℝ)) (q := (331243 / 500000 : ℝ)) (q2 := (342353 / 500000 : ℝ)) (r := (20189 / 25000 : ℝ)) (e1 := 1 / 2 ^ 30)
    (e2 := 1 / 2 ^ 30) (N := 22) high18' hρ hρ1 (by rw [hρ2]; norm_num) hbb (by norm_num) hG h9 hcap (by norm_num)
    (by norm_num) (by norm_num)
    (fun x h0 _ h2 => gam_lin h0 ((gu x h0 h2).trans_lt (by norm_num)) (by nlinarith) (key x h0 h2) hbb.le (by norm_num) (by linarith))
    (fun x h0 _ h2 => q_of h0 (gu x h0 h2) hbb hbm (by norm_num) (by norm_num) (by norm_num [P5]))
    (fun x h0 _ h2 => q2_of h0 (gu x h0 h2) hbb hbm (by norm_num) (by norm_num) (by norm_num) (by norm_num [P5]))
    (fun x h0 _ h2 => r_of (gu x h0 h2) hbm (by norm_num) (by norm_num) (by norm_num) (by norm_num [P5]) hbb)
    ?_ (by norm_num [high18']) (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num [high18'])
    (le_trans (mul_le_mul_of_nonneg_left hEs (sq_nonneg _)) (by norm_num [high18', EpsiSqB, ExpB])) (by norm_num [high18'])
    (le_trans (mul_le_mul_of_nonneg_left hEp (by norm_num)) (by norm_num [high18', EpsiB, ExpB]))
    (by norm_num [high18']) (by norm_num [high18']) (by norm_num) ?_
    (c1_of (mC := 43) (yC := (35603 / 62500 : ℝ)) (by norm_num) (by norm_num) le_rfl (by norm_num) hEp (by norm_num) (by norm_num)
      (by norm_num [high18', EpsiB, ExpB]))
    (c2_of (mC2 := 29) (yC2 := (17469 / 200000 : ℝ)) (by norm_num) le_rfl (by norm_num) (by norm_num) hEs (by norm_num) (by norm_num)
      (by norm_num [high18', EpsiSqB, ExpB]))
    (by norm_num [high18']) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (m1r_of (mR := 12) (yR := (501351 / 1000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [high18', ExpB]))
    (m2r_of (mR2 := 0) (yR2 := (24449 / 200000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [high18', ExpB]))
    (by norm_num) (zc_of hbb hbm (by norm_num) (by norm_num)) (by linarith)
    (le_trans (mul_le_mul_of_nonneg_left hPt (by norm_num)) (by norm_num [high18', PtB, ExpB]))
    (le_trans (mul_le_mul_of_nonneg_left hPt (by norm_num)) (by norm_num [high18', PtB, ExpB])) (by norm_num [high18'])
  · show (166 / 165 : ℝ) * bb ^ 2 ≤ (29992307 / 10000000000 : ℝ)
    linarith
  · linarith
  · linarith

noncomputable def wide18 : StepC :=
  ⟨(49439 / 12500000 : ℝ), (22423 / 12500 : ℝ), (10037373 / 10000000 : ℝ), (411 / 25000000000000 : ℝ), (479 / 125000000000000000000000 : ℝ), (10039 / 10000000000000000000000000 : ℝ),
    (1077 / 250000000000000 : ℝ), (21209 / 10000 : ℝ), (4099 / 50 : ℝ),
    (32779 / 1684996666696914987166688442938726917102321526408785780068975640576 : ℝ), (262187 / 1329227995784915872903807060280344576 : ℝ)⟩
noncomputable def wide18' : StepC :=
  ⟨(49439 / 12500000 : ℝ), (3521 / 1250 : ℝ), (10037373 / 10000000 : ℝ), (411 / 25000000000000 : ℝ), (479 / 125000000000000000000000 : ℝ), (10039 / 10000000000000000000000000 : ℝ),
    (1077 / 250000000000000 : ℝ), (21209 / 10000 : ℝ), (4099 / 50 : ℝ),
    (32779 / 1684996666696914987166688442938726917102321526408785780068975640576 : ℝ), (262187 / 1329227995784915872903807060280344576 : ℝ)⟩

set_option maxHeartbeats 1600000 in
theorem wide18_ok {ρ bb Smax cap : ℝ} {A : Acts Y V} (hρ : 0 < ρ) (hρ2 : ρ ^ 2 = (165 / 166 : ℝ))
    (hb1 : (6000003 / 125000000 : ℝ) ≤ bb) (hbm : bb ≤ (1254000627 / 20000000000 : ℝ)) (h9 : (1799999 / 200000 : ℝ) * bb ≤ Smax) (hcap : (16799991 / 1000000 : ℝ) * bb ≤ cap)
    (hG : Gate ρ bb Smax cap (369 / 500) (989 / 1000) (1 / 2 ^ 41) A) :
    StepOK ρ Smax cap (369 / 500) (1 / 2 ^ 41) A wide18 := by
  have hρ1 : ρ < 1 := by nlinarith
  have hbb : 0 < bb := lt_of_lt_of_le (by norm_num) hb1
  have key : ∀ x : ℝ, 0 < x → x * Real.exp ((1799999 / 200000 : ℝ) * bb) ≤ 989 / 1000 →
      x * ((308067 / 200000 : ℝ) * (1 + (1799999 / 200000 : ℝ) * (bb - (6000003 / 125000000 : ℝ)))) ≤ 989 / 1000 := fun x h0 h2 =>
    (mul_le_mul_of_nonneg_left (exp_ge (by norm_num) (by norm_num) hb1
      (by norm_num [sum_range_succ, Nat.factorial])) h0.le).trans h2
  have gu : ∀ x : ℝ, 0 < x → x * Real.exp ((1799999 / 200000 : ℝ) * bb) ≤ 989 / 1000 → x ≤ (642069 / 1000000 : ℝ) := fun x h0 h2 => by
    have := key x h0 h2
    nlinarith [mul_nonneg h0.le (sub_nonneg.2 hb1)]
  have hEp := epsi_B (τ0 := (1794569 / 200000 : ℝ)) (s1 := (251559 / 4000000 : ℝ)) (m := 57) (y := (14529 / 31250 : ℝ)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hEs := epsiSq_B (τ0 := (1794569 / 200000 : ℝ)) (s1 := (251559 / 4000000 : ℝ)) (m := 56) (y := (23751 / 40000 : ℝ)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hPt := pt_B (z0 := (2089757 / 125000 : ℝ)) (m := 201) (y := (212057 / 500000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have hb2 : bb ^ 2 ≤ (1254000627 / 20000000000 : ℝ) ^ 2 := pow_le_pow_left₀ hbb.le hbm 2
  refine StepOK.odds (c := wide18') ?_ fun j a => ?_
  rotate_left
  · have h1 := gu _ (hG.g_pos j a) (le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h9) (hG.g_pos j a).le) (hG.c_le j a))
    rw [div_le_iff₀ (by linarith)]
    linarith
  refine stepOK_gen (κ := (1799999 / 200000 : ℝ)) (Aρ := (166 / 165 : ℝ)) (τ0 := (1794569 / 200000 : ℝ)) (s1 := (251559 / 4000000 : ℝ))
    (z0 := (2089757 / 125000 : ℝ)) (ccap := (16799991 / 1000000 : ℝ)) (kc := 9 / 2) (k1 := (4 : ℝ)) (kK := (99 / 25 : ℝ))
    (Γ := (10763 / 125000 : ℝ)) (q := (83641 / 125000 : ℝ)) (q2 := (349441 / 500000 : ℝ)) (r := (412547 / 500000 : ℝ)) (e1 := 1 / 2 ^ 30)
    (e2 := 1 / 2 ^ 30) (N := 22) wide18' hρ hρ1 (by rw [hρ2]; norm_num) hbb (by norm_num) hG h9 hcap (by norm_num)
    (by norm_num) (by norm_num)
    (fun x h0 _ h2 => gam_lin h0 ((gu x h0 h2).trans_lt (by norm_num)) (by nlinarith) (key x h0 h2) hbb.le (by norm_num) (by linarith))
    (fun x h0 _ h2 => q_of h0 (gu x h0 h2) hbb hbm (by norm_num) (by norm_num) (by norm_num [P5]))
    (fun x h0 _ h2 => q2_of h0 (gu x h0 h2) hbb hbm (by norm_num) (by norm_num) (by norm_num) (by norm_num [P5]))
    (fun x h0 _ h2 => r_of (gu x h0 h2) hbm (by norm_num) (by norm_num) (by norm_num) (by norm_num [P5]) hbb)
    ?_ (by norm_num [wide18']) (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num [wide18'])
    (le_trans (mul_le_mul_of_nonneg_left hEs (sq_nonneg _)) (by norm_num [wide18', EpsiSqB, ExpB])) (by norm_num [wide18'])
    (le_trans (mul_le_mul_of_nonneg_left hEp (by norm_num)) (by norm_num [wide18', EpsiB, ExpB]))
    (by norm_num [wide18']) (by norm_num [wide18']) (by norm_num) ?_
    (c1_of (mC := 43) (yC := (35603 / 62500 : ℝ)) (by norm_num) (by norm_num) le_rfl (by norm_num) hEp (by norm_num) (by norm_num)
      (by norm_num [wide18', EpsiB, ExpB]))
    (c2_of (mC2 := 29) (yC2 := (17469 / 200000 : ℝ)) (by norm_num) le_rfl (by norm_num) (by norm_num) hEs (by norm_num) (by norm_num)
      (by norm_num [wide18', EpsiSqB, ExpB]))
    (by norm_num [wide18']) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (m1r_of (mR := 11) (yR := (374581 / 1000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [wide18', ExpB]))
    (m2r_of (mR2 := 0) (yR2 := (693 / 6250 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [wide18', ExpB]))
    (by norm_num) (zc_of hbb hbm (by norm_num) (by norm_num)) (by linarith)
    (le_trans (mul_le_mul_of_nonneg_left hPt (by norm_num)) (by norm_num [wide18', PtB, ExpB]))
    (le_trans (mul_le_mul_of_nonneg_left hPt (by norm_num)) (by norm_num [wide18', PtB, ExpB])) (by norm_num [wide18'])
  · show (166 / 165 : ℝ) * bb ^ 2 ≤ (49439 / 12500000 : ℝ)
    linarith
  · linarith
  · linarith

end MoulinTracked.Proof.Closing
