import Moulin.Proof.Window.GateNumA

namespace Moulin.Proof.Window.NumA
open Moulin.Proof.Window

variable {τ : Ty} {P : Par τ} {k : Cst}

structure Row (P : Par τ) (k : Cst) (Th ThM : ℕ) (b : ℝ) : Prop extends Bund P k where
  Thf : P.Th = Th
  ThMf : P.ThM = ThM
  bf : k.b = b
  Smax : k.Smax = 9 * b
  cap : k.cap = 84 / 5 * b
  ρ0 : k.ρ0 = 9 / 2 ^ 45

noncomputable def CIDQ : ℝ := 178288917243449132264163907439 / 500000000000000000000000000000000000000000

noncomputable def gateNumRow {Th ThM : ℕ} {b lTh uM uS : ℝ} (η : ℝ) (h : Row P k Th ThM b)
    (hne : ∀ l : ZMod τ.Pm, ∃ lam, P.Dc * lam < τ.Pm ∧ P.cell l lam)
    (hTh : lTh ≤ Real.exp (1 / 2834602974720 * (Th : ℝ)))
    (hM : Real.exp (1 / 2834602974720 * (ThM : ℝ) / 8) ≤ uM)
    (hS : Real.exp (9 * b) ≤ uS) (hl0 : 0 < lTh)
    (c1 : Th + 2 * 2 ^ 37 < ThM) (c2 : ThM ≤ 16476570255361) (c3 : 0 ≤ b) (cη : 0 ≤ η) (cη1 : η ≤ 1)
    (c4 : 9 * b * 2834602974720 + 4 * 2 ^ 31 ≤ (Th : ℝ))
    (c4' : (9 * b + η) * 2834602974720 + 4 * 2 ^ 31 < (Th : ℝ) + 1)
    (c5 : (ThM : ℝ) + (84 / 5 * b + η) * 2834602974720 < 3 * 2 ^ 42 + 1)
    (c6 : 3 * 2 ^ 42 + 4 * 2 ^ 31 + (84 / 5 * b + η) * 2834602974720 ≤ (16476570255361 : ℝ))
    (cηh : (1 / ((16476570255361 : ℝ) - 1) * (84 / 5 * b) +
      (1 / ((16476570255361 : ℝ) - 1) + (1 / ((16476570255361 : ℝ) - 1)) ^ 2) * b ^ 2 / 2) /
        (1 - 1 / ((16476570255361 : ℝ) - 1)) ≤ η)
    (cSb : (1 + 1 / ((16476570255361 : ℝ) - 1)) * b ^ 2 / 2 ≤ 9 * b)
    (cρh : (1 + δv) * (1 + 35 / 10 ^ 16) * (1 + η + η ^ 2) ≤ 1 + 9 / 2 ^ 45)
    (cρl : 1 - 9 / 2 ^ 45 ≤ (1 - δv) * (1 - 35 / 10 ^ 16) * (1 - η))
    (c7 : CIDQ * (1 / lTh) / ((1 / 2834602974720) / (1 + 1 / 2834602974720)) ≤
      (1 - δv) * (1 - 35 / 10 ^ 16) * (369 / 500))
    (c8 : CIDQ * (1 / lTh - 1 / uM ^ 8) / ((1 / 2834602974720) / (1 + 1 / 2834602974720)) * uS ≤
      99 / 100) :
    GateNum P k :=
  have hl := hlam h.toBund
  have hl0' : 0 < k.lam := by rw [hl]; norm_num
  have e : k.nat = 2834602974720 := by rw [Cst.nat, h.α]; norm_num
  have eT : Real.exp (-(k.lam * (P.Th : ℝ))) ≤ 1 / lTh := by
    rw [Real.exp_neg, ← one_div, h.Thf]
    exact one_div_le_one_div_of_le hl0 (by rw [hl]; exact hTh)
  have eM : 1 / uM ^ 8 ≤ Real.exp (-(k.lam * (P.ThM : ℝ))) := by
    rw [Real.exp_neg, ← one_div, h.ThMf]
    have e8 : Real.exp (k.lam * (ThM : ℝ)) = Real.exp (1 / 2834602974720 * (ThM : ℝ) / 8) ^ 8 := by
      rw [← Real.exp_nat_mul, hl]; congr 1; push_cast; ring
    rw [e8]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (Real.exp_pos _).le hM 8)
  have eη : Real.exp η ≤ 1 + η + η ^ 2 := by
    have := Real.exp_bound' cη cη1 (n := 2) (by norm_num)
    simp [Finset.sum_range_succ] at this; nlinarith
  have eη' : 1 - η ≤ Real.exp (-η) := by have := Real.add_one_le_exp (-η); linarith
  { δb := δbv
    δt := δtv
    δ := δv
    eF := 35 / 10 ^ 16
    η0 := η
    Dc_pos := by rw [h.Dc]; norm_num
    cells := by rw [h.Dc, h.Thf, h.ThMf]; exact c1
    ThM_le := by rw [h.ThMf, h.Pm]; exact c2
    ne := hne
    P_ge := by rw [h.Pm]; norm_num
    dig_le := by intro i; rw [h.dig]; fin_cases i <;> norm_num [cv]
    top_le := by rw [h.top]; norm_num
    δb_nn := by intro i; fin_cases i <;> norm_num [δbv]
    δt_nn := by norm_num [δtv]
    δb_le := by intro i; fin_cases i <;> norm_num [δbv]
    δt_le := by norm_num [δtv]
    dig1 := fun i => (dpair h.toBund i).1
    dig0 := fun i => (dpair h.toBund i).2
    top := topB h.toBund
    δ_hi := dHi
    δ_lo := dLo
    δ_lt := by norm_num [δv]
    eF_lt := by norm_num
    rip := ripA h.toBund
    η_nn := cη
    η_hi := by unfold epsP; rw [h.Pm, h.cap, h.bf]; push_cast; exact cηh
    ρ_hi := by
      rw [h.ρ0]
      calc (1 + δv) * (1 + 35 / 10 ^ 16) * Real.exp η ≤ (1 + δv) * (1 + 35 / 10 ^ 16) * (1 + η + η ^ 2) :=
            mul_le_mul_of_nonneg_left eη (by norm_num [δv])
        _ ≤ _ := cρh
    ρ_lo := by
      rw [h.ρ0]
      exact cρl.trans (mul_le_mul_of_nonneg_left eη' (by norm_num [δv]))
    ρ0_lt := by rw [h.ρ0]; norm_num
    Cp_eq := h.Cp
    Smax_nn := by rw [h.Smax]; linarith
    Smax_b := by unfold epsP; rw [h.Pm, h.Smax, h.bf]; push_cast; exact cSb
    Th_lo := by rw [h.Smax, h.Thf, e]; unfold hU; exact c4
    Th_lo2 := by rw [h.Smax, h.Thf, e]; unfold hU; exact c4'
    ThM_hi := by rw [h.ThMf, h.cap, e]; unfold WU; exact c5
    P_hi := by rw [h.Pm, h.cap, e]; unfold WU hU; push_cast; exact c6
    gb := by
      unfold gcT
      rw [h.Cp, h.gb]
      have hd := eLam h.toBund
      have hd0 : 0 < k.lam / (1 + k.lam) := by positivity
      have hCQ : 0 ≤ CIDQ := by unfold CIDQ; norm_num
      calc Cid k * Real.exp (-(k.lam * P.Th)) / (1 - Real.exp (-k.lam))
          ≤ CIDQ * (1 / lTh) / (k.lam / (1 + k.lam)) :=
            div_le_div₀ (mul_nonneg hCQ (by positivity))
              (mul_le_mul (cidU h.toBund) eT (Real.exp_pos _).le hCQ) hd0 hd
        _ ≤ _ := by rw [hl]; exact c7
    cb := by
      unfold gsup
      rw [h.Cp, h.cb]
      have hd := eLam h.toBund
      have hd0 : 0 < k.lam / (1 + k.lam) := by positivity
      have hThle : (P.Th : ℝ) ≤ P.ThM := by
        rw [h.Thf, h.ThMf]; exact_mod_cast (le_trans (Nat.le_add_right _ _) c1.le)
      have hdiff : 0 ≤ Real.exp (-(k.lam * P.Th)) - Real.exp (-(k.lam * P.ThM)) := by
        rw [sub_nonneg]; exact Real.exp_le_exp.2 (by nlinarith)
      have hS' : Real.exp k.Smax ≤ uS := by rw [h.Smax]; exact hS
      have hCQ : 0 ≤ CIDQ := by unfold CIDQ; norm_num
      have hsub : 0 ≤ 1 / lTh - 1 / uM ^ 8 := by linarith
      have hq : 0 ≤ CIDQ * (1 / lTh - 1 / uM ^ 8) / (k.lam / (1 + k.lam)) :=
        div_nonneg (mul_nonneg hCQ hsub) hd0.le
      calc Cid k * (Real.exp (-(k.lam * P.Th)) - Real.exp (-(k.lam * P.ThM))) /
            (1 - Real.exp (-k.lam)) * Real.exp k.Smax
          ≤ CIDQ * (1 / lTh - 1 / uM ^ 8) / (k.lam / (1 + k.lam)) * uS :=
            mul_le_mul (div_le_div₀ (mul_nonneg hCQ hsub)
              (mul_le_mul (cidU h.toBund) (by linarith) hdiff hCQ) hd0 hd) hS' (Real.exp_pos _).le hq
        _ ≤ 99 / 100 := by rw [hl]; exact c8
    cb_le := by rw [h.cb]; norm_num }

end Moulin.Proof.Window.NumA
