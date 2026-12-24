import MoulinTracked.Proof.Game.Step
import MoulinTracked.Proof.Signs.StepLem
import Moulin.Proof.Renyi.AdStepH2

open Finset

namespace MoulinTracked.Proof.Closing

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad Moulin.Proof.Renyi.Ad.StepP Moulin.Proof.Renyi.Ad.StepLP

variable {ι : Type} [Fintype ι] [DecidableEq ι] {J : Type} [Fintype J] [DecidableEq J] {V : Type} {Y : Layout ι J}

noncomputable def low35 : StepC :=
  ⟨(960001 / 400000000 : ℝ), (3521 / 1250 : ℝ), (2511071 / 2500000 : ℝ), (1181 / 50000000000000 : ℝ), (1147 / 100000000000000000000000 : ℝ), (30039 / 10000000000000000000000000 : ℝ),
    (6187 / 1000000000000000 : ℝ), (1927 / 625 : ℝ), (3721 / 50 : ℝ),
    (3526049 / 1684996666696914987166688442938726917102321526408785780068975640576 : ℝ), (2719313 / 1329227995784915872903807060280344576 : ℝ)⟩

set_option maxHeartbeats 1600000 in
theorem low35_ok {ρ bb Smax cap : ℝ} {A : Acts Y V} (hρ : 0 < ρ) (hρ2 : ρ ^ 2 = (24 / 25 : ℝ))
    (hbb : 0 < bb) (hbm : bb ≤ (6000003 / 125000000 : ℝ)) (h9 : (1799999 / 200000 : ℝ) * bb ≤ Smax) (hcap : (16799991 / 1000000 : ℝ) * bb ≤ cap)
    (hG : Gate ρ bb Smax cap (369 / 500) (989 / 1000) (1 / 2 ^ 41) A) :
    StepOK ρ Smax cap (369 / 500) (1 / 2 ^ 41) A low35 := by
  have hρ1 : ρ < 1 := by nlinarith
  have hC : NumH.C bb := ⟨hbb, by nlinarith⟩
  have hGx : ∀ x : ℝ, 0 < x → x ≤ 369 / 500 → x * Real.exp ((1799999 / 200000 : ℝ) * bb) ≤ 989 / 1000 → NumH.G x bb := by
    intro x h0 h1 h2
    refine ⟨h0, h1, ?_⟩
    have m := margin (a := (1799999 / 200000 : ℝ) * bb) (b := 9 * bb) (by nlinarith)
    have p := Real.exp_pos (9 * bb)
    have p' := Real.exp_pos ((1799999 / 200000 : ℝ) * bb)
    nlinarith [mul_le_mul_of_nonneg_left m h0.le]
  have hEp := epsi_B (τ0 := (4409079 / 500000 : ℝ)) (s1 := (2449491 / 50000000 : ℝ)) (m := 55) (y := (13529 / 25000 : ℝ)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hEs := epsiSq_B (τ0 := (4409079 / 500000 : ℝ)) (s1 := (2449491 / 50000000 : ℝ)) (m := 55) (y := (2729 / 25000 : ℝ)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hPt := pt_B (z0 := (16437047 / 1000000 : ℝ)) (m := 194) (y := (617703 / 1000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have hb2 : bb ^ 2 ≤ (6000003 / 125000000 : ℝ) ^ 2 := pow_le_pow_left₀ hbb.le hbm 2
  refine stepOK_gen (κ := (1799999 / 200000 : ℝ)) (Aρ := (25 / 24 : ℝ)) (τ0 := (4409079 / 500000 : ℝ)) (s1 := (2449491 / 50000000 : ℝ))
    (z0 := (16437047 / 1000000 : ℝ)) (ccap := (16799991 / 1000000 : ℝ)) (kc := 9 / 2) (k1 := (5 : ℝ)) (kK := (97 / 20 : ℝ))
    (Γ := (922 / 10000 : ℝ)) (q := (7536 / 10000 : ℝ)) (q2 := (809869 / 1000000 : ℝ)) (r := (8692 / 10000 : ℝ)) (e1 := 1 / 2 ^ 30)
    (e2 := 1 / 2 ^ 30) (N := 40) low35 hρ hρ1 (by rw [hρ2]; norm_num) hbb (by norm_num) hG h9 hcap (by norm_num)
    (by norm_num) (by norm_num)
    (fun x h0 h1 h2 => NumH.gam_b hC (hGx x h0 h1 h2))
    (fun x h0 h1 h2 => by
      have := NumH.q_b hC (hGx x h0 h1 h2)
      convert this using 4; norm_num)
    (fun x h0 h1 _ => q2_of h0 h1 hbb hbm (by norm_num) (by norm_num) (by norm_num) (by norm_num [P5]))
    (fun x h0 h1 h2 => NumH.r_b hC (hGx x h0 h1 h2))
    ?_ (by norm_num [low35]) (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num [low35])
    (le_trans (mul_le_mul_of_nonneg_left hEs (sq_nonneg _)) (by norm_num [low35, EpsiSqB, ExpB])) (by norm_num [low35])
    (le_trans (mul_le_mul_of_nonneg_left hEp (by norm_num)) (by norm_num [low35, EpsiB, ExpB]))
    (by norm_num [low35]) (by norm_num [low35]) (by norm_num) ?_
    (c1_of (mC := 43) (yC := (35603 / 62500 : ℝ)) (by norm_num) (by norm_num) le_rfl (by norm_num) hEp (by norm_num) (by norm_num)
      (by norm_num [low35, EpsiB, ExpB]))
    (c2_of (mC2 := 28) (yC2 := (419981 / 1000000 : ℝ)) (by norm_num) le_rfl (by norm_num) (by norm_num) hEs (by norm_num) (by norm_num)
      (by norm_num [low35, EpsiSqB, ExpB]))
    (by norm_num [low35]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (m1r_of (mR := 18) (yR := (121 / 10000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [low35, ExpB]))
    (m2r_of (mR2 := 0) (yR2 := (237447 / 1000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [low35, ExpB]))
    (by norm_num) (zc_of hbb hbm (by norm_num) (by norm_num)) (by linarith)
    (le_trans (mul_le_mul_of_nonneg_left hPt (by norm_num)) (by norm_num [low35, PtB, ExpB]))
    (le_trans (mul_le_mul_of_nonneg_left hPt (by norm_num)) (by norm_num [low35, PtB, ExpB])) (by norm_num [low35])
  · show (25 / 24 : ℝ) * bb ^ 2 ≤ (960001 / 400000000 : ℝ)
    linarith
  · linarith
  · linarith

noncomputable def high35 : StepC :=
  ⟨(8550243 / 2500000000 : ℝ), (22423 / 12500 : ℝ), (627417 / 625000 : ℝ), (3013 / 100000000000000 : ℝ), (1427 / 100000000000000000000000 : ℝ), (7473 / 2000000000000000000000000 : ℝ),
    (7893 / 1000000000000000 : ℝ), (20459 / 10000 : ℝ), (1952 / 25 : ℝ),
    (949011 / 421249166674228746791672110734681729275580381602196445017243910144 : ℝ), (22043 / 10384593717069655257060992658440192 : ℝ)⟩
noncomputable def high35' : StepC :=
  ⟨(8550243 / 2500000000 : ℝ), (3521 / 1250 : ℝ), (627417 / 625000 : ℝ), (3013 / 100000000000000 : ℝ), (1427 / 100000000000000000000000 : ℝ), (7473 / 2000000000000000000000000 : ℝ),
    (7893 / 1000000000000000 : ℝ), (20459 / 10000 : ℝ), (1952 / 25 : ℝ),
    (949011 / 421249166674228746791672110734681729275580381602196445017243910144 : ℝ), (22043 / 10384593717069655257060992658440192 : ℝ)⟩

set_option maxHeartbeats 1600000 in
theorem high35_ok {ρ bb Smax cap : ℝ} {A : Acts Y V} (hρ : 0 < ρ) (hρ2 : ρ ^ 2 = (24 / 25 : ℝ))
    (hb1 : (6000003 / 125000000 : ℝ) ≤ bb) (hbm : bb ≤ (1146000573 / 20000000000 : ℝ)) (h9 : (1799999 / 200000 : ℝ) * bb ≤ Smax) (hcap : (16799991 / 1000000 : ℝ) * bb ≤ cap)
    (hG : Gate ρ bb Smax cap (369 / 500) (989 / 1000) (1 / 2 ^ 41) A) :
    StepOK ρ Smax cap (369 / 500) (1 / 2 ^ 41) A high35 := by
  have hρ1 : ρ < 1 := by nlinarith
  have hbb : 0 < bb := lt_of_lt_of_le (by norm_num) hb1
  have key : ∀ x : ℝ, 0 < x → x * Real.exp ((1799999 / 200000 : ℝ) * bb) ≤ 989 / 1000 →
      x * ((308067 / 200000 : ℝ) * (1 + (1799999 / 200000 : ℝ) * (bb - (6000003 / 125000000 : ℝ)))) ≤ 989 / 1000 := fun x h0 h2 =>
    (mul_le_mul_of_nonneg_left (exp_ge (by norm_num) (by norm_num) hb1
      (by norm_num [sum_range_succ, Nat.factorial])) h0.le).trans h2
  have gu : ∀ x : ℝ, 0 < x → x * Real.exp ((1799999 / 200000 : ℝ) * bb) ≤ 989 / 1000 → x ≤ (642069 / 1000000 : ℝ) := fun x h0 h2 => by
    have := key x h0 h2
    nlinarith [mul_nonneg h0.le (sub_nonneg.2 hb1)]
  have hEp := epsi_B (τ0 := (4409079 / 500000 : ℝ)) (s1 := (36551 / 625000 : ℝ)) (m := 55) (y := (499437 / 1000000 : ℝ)) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hEs := epsiSq_B (τ0 := (4409079 / 500000 : ℝ)) (s1 := (36551 / 625000 : ℝ)) (m := 54) (y := (135377 / 200000 : ℝ)) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)
  have hPt := pt_B (z0 := (16432491 / 1000000 : ℝ)) (m := 194) (y := (542827 / 1000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num)
  have hb2 : bb ^ 2 ≤ (1146000573 / 20000000000 : ℝ) ^ 2 := pow_le_pow_left₀ hbb.le hbm 2
  refine StepOK.odds (c := high35') ?_ fun j a => ?_
  rotate_left
  · have h1 := gu _ (hG.g_pos j a) (le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h9) (hG.g_pos j a).le) (hG.c_le j a))
    rw [div_le_iff₀ (by linarith)]
    linarith
  refine stepOK_gen (κ := (1799999 / 200000 : ℝ)) (Aρ := (25 / 24 : ℝ)) (τ0 := (4409079 / 500000 : ℝ)) (s1 := (36551 / 625000 : ℝ))
    (z0 := (16432491 / 1000000 : ℝ)) (ccap := (16799991 / 1000000 : ℝ)) (kc := 9 / 2) (k1 := (41 / 10 : ℝ)) (kK := (3977 / 1000 : ℝ))
    (Γ := (10763 / 125000 : ℝ)) (q := (664591 / 1000000 : ℝ)) (q2 := (690069 / 1000000 : ℝ)) (r := (812103 / 1000000 : ℝ)) (e1 := 1 / 2 ^ 30)
    (e2 := 1 / 2 ^ 30) (N := 22) high35' hρ hρ1 (by rw [hρ2]; norm_num) hbb (by norm_num) hG h9 hcap (by norm_num)
    (by norm_num) (by norm_num)
    (fun x h0 _ h2 => gam_lin h0 ((gu x h0 h2).trans_lt (by norm_num)) (by nlinarith) (key x h0 h2) hbb.le (by norm_num) (by linarith))
    (fun x h0 _ h2 => q_of h0 (gu x h0 h2) hbb hbm (by norm_num) (by norm_num) (by norm_num [P5]))
    (fun x h0 _ h2 => q2_of h0 (gu x h0 h2) hbb hbm (by norm_num) (by norm_num) (by norm_num) (by norm_num [P5]))
    (fun x h0 _ h2 => r_of (gu x h0 h2) hbm (by norm_num) (by norm_num) (by norm_num) (by norm_num [P5]) hbb)
    ?_ (by norm_num [high35']) (by norm_num) (by norm_num) (by norm_num) ?_ (by norm_num) (by norm_num [high35'])
    (le_trans (mul_le_mul_of_nonneg_left hEs (sq_nonneg _)) (by norm_num [high35', EpsiSqB, ExpB])) (by norm_num [high35'])
    (le_trans (mul_le_mul_of_nonneg_left hEp (by norm_num)) (by norm_num [high35', EpsiB, ExpB]))
    (by norm_num [high35']) (by norm_num [high35']) (by norm_num) ?_
    (c1_of (mC := 43) (yC := (35603 / 62500 : ℝ)) (by norm_num) (by norm_num) le_rfl (by norm_num) hEp (by norm_num) (by norm_num)
      (by norm_num [high35', EpsiB, ExpB]))
    (c2_of (mC2 := 28) (yC2 := (419981 / 1000000 : ℝ)) (by norm_num) le_rfl (by norm_num) (by norm_num) hEs (by norm_num) (by norm_num)
      (by norm_num [high35', EpsiSqB, ExpB]))
    (by norm_num [high35']) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
    (m1r_of (mR := 12) (yR := (79669 / 1000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [high35', ExpB]))
    (m2r_of (mR2 := 0) (yR2 := (159659 / 1000000 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [high35', ExpB]))
    (by norm_num) (zc_of hbb hbm (by norm_num) (by norm_num)) (by linarith)
    (le_trans (mul_le_mul_of_nonneg_left hPt (by norm_num)) (by norm_num [high35', PtB, ExpB]))
    (le_trans (mul_le_mul_of_nonneg_left hPt (by norm_num)) (by norm_num [high35', PtB, ExpB])) (by norm_num [high35'])
  · show (25 / 24 : ℝ) * bb ^ 2 ≤ (8550243 / 2500000000 : ℝ)
    linarith
  · linarith
  · linarith

end MoulinTracked.Proof.Closing
