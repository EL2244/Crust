import Moulin.Proof.Lines.Chain.GateMain
import Moulin.Proof.Lines.Noise.Deviation18
import Moulin.Proof.Window.GateMain
/-! # The test is fair at the scales 6 and 24, on the variance of lines in 18 directions -/
noncomputable section
namespace Block.Wide
open Common Moulin Classical Finset Shared.Games
open Moulin.Proof.Lines Moulin.Proof.Lines.Test Moulin.Proof.Lines.Noise18 Moulin.Proof.Window Moulin.Proof.Renyi.Ad
open Shared.Gauss (Chal)
open scoped ENNReal
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false

theorem cert : (1 / (16476570255361 - 1) * (84 / 5 * (62391 / 1000000)) + (1 / (16476570255361 - 1) + (1 / (16476570255361 - 1)) ^ 2) *
      (62391 / 1000000) ^ 2 / 2) / (1 - 1 / (16476570255361 - 1)) ≤ (638 / 10000000000000000 : ℚ) ∧
    (1 + Noise18.delq) * (1 + Noise18.eFq) * (1 + (638 / 10000000000000000) + (638 / 10000000000000000) ^ 2) ≤ 1 + 1 / 2 ^ 41 ∧
    1 - 1 / 2 ^ 41 ≤ (1 - Noise18.delq) * (1 - Noise18.eFq) * (1 - (638 / 10000000000000000)) ∧
    Noise18.cidq * (1 / Noise18.tay (Noise18.lamq * 1616696263796)) / (Noise18.lamq / (1 + Noise18.lamq)) ≤ (1 - Noise18.delq) * (1 - Noise18.eFq) * (369 / 500) ∧
    Noise18.cidq * (1 / Noise18.tay (Noise18.lamq * 1616696263796) - 1 / Noise18.tayU (Noise18.lamq * 10192341052131 / 4) ^ 4) / (Noise18.lamq / (1 + Noise18.lamq)) *
      Noise18.tayU (9 * (62391 / 1000000)) ≤ 989 / 1000 ∧
    0 < Noise18.tay (Noise18.lamq * 1616696263796) ∧ 0 ≤ Noise18.lamq * 1616696263796 ∧ 0 ≤ Noise18.lamq * 10192341052131 / 4 ∧
    Noise18.lamq * 10192341052131 / 4 ≤ 1 ∧ 0 ≤ 9 * (62391 / 1000000 : ℚ) ∧ 9 * (62391 / 1000000 : ℚ) ≤ 1 := by decide +kernel

variable [Moulin.Proof.Lines.Kit] {r : Moulin.Proof.Lines.Row} (hv : Moulin.Proof.Lines.Kit.src.variance = 477308375200) (hd : Test.digits = cv18)
  (ht : ((th 11, th 12) : ℕ × ℕ) = ct18) (lo : r.wlo = 1616696263796) (hi : r.whi = 10192341052131)
include hv in
theorem lam (b cb r0 : ℝ) : (cst b cb r0).lam = Noise18.lamq := by
  show 1 / (6 * Moulin.Proof.Lines.Kit.src.variance) = _
  rw [hv]; norm_num [Noise18.lamq]
include hv in
theorem nat (b cb r0 : ℝ) : (cst b cb r0).nat = 2863850251200 := by
  show 6 * Moulin.Proof.Lines.Kit.src.variance = _
  rw [hv]; norm_num

def gateNum (c : Chal) (s : Pair) :
    GateNum (par r c s) (cst (62391 / 1000000) (989 / 1000) (1 / 2 ^ 41)) :=
  have hl := lam hv (62391 / 1000000) (989 / 1000) (1 / 2 ^ 41)
  have hn := nat hv (62391 / 1000000) (989 / 1000) (1 / 2 ^ 41)
  have hP : ((ty.Pm : ℕ) : ℝ) = 16476570255361 := by norm_cast
  have hT : (((par r c s).Th : ℕ) : ℝ) = 1616696263796 := by show ((r.wlo : ℕ) : ℝ) = _; rw [lo]; norm_num
  have hM : (((par r c s).ThM : ℕ) : ℝ) = 10192341052131 := by show ((r.whi : ℕ) : ℝ) = _; rw [hi]; norm_num
  have C := cert
  have eT : Real.exp (-((cst (62391 / 1000000) (989 / 1000) (1 / 2 ^ 41)).lam * (par r c s).Th)) ≤
      1 / (Noise18.tay (Noise18.lamq * 1616696263796) : ℝ) := by
    have := Noise18.expneg_le (x := Noise18.lamq * 1616696263796) C.2.2.2.2.2.2.1 C.2.2.2.2.2.1
    rw [hl, hT]; push_cast at this; exact this
  have eM : 1 / (Noise18.tayU (Noise18.lamq * 10192341052131 / 4) : ℝ) ^ 4 ≤
      Real.exp (-((cst (62391 / 1000000) (989 / 1000) (1 / 2 ^ 41)).lam * (par r c s).ThM)) := by
    have := Noise18.le_expneg (x := Noise18.lamq * 10192341052131) C.2.2.2.2.2.2.2.1 C.2.2.2.2.2.2.2.2.1
    rw [hl, hM]; push_cast at this; exact this
  have eη : Real.exp ((638 / 10000000000000000 : ℚ) : ℝ) ≤ 1 + ((638 / 10000000000000000 : ℚ) : ℝ) + ((638 / 10000000000000000 : ℚ) : ℝ) ^ 2 := by
    have h0 : (0 : ℝ) ≤ ((638 / 10000000000000000 : ℚ) : ℝ) := by norm_num
    have := Real.exp_bound' h0 (by norm_num) (n := 2) (by norm_num)
    simp [Finset.sum_range_succ] at this; nlinarith
  have hd0 : (0 : ℝ) < (Noise18.lamq : ℝ) / (1 + Noise18.lamq) := by norm_num [Noise18.lamq]
  have hCQ : (0 : ℝ) ≤ Noise18.cidq := by norm_num [Noise18.cidq]
  have hcid : (cst (62391 / 1000000) (989 / 1000) (1 / 2 ^ 41)).Cp ≤ Noise18.cidq := (cp_eq _ _ _).trans_le (cid18 hl)
  have hS : Real.exp (cst (62391 / 1000000) (989 / 1000) (1 / 2 ^ 41)).Smax ≤ (Noise18.tayU (9 * (62391 / 1000000)) : ℝ) := by
    have := Noise18.le_tayU C.2.2.2.2.2.2.2.2.2.1 C.2.2.2.2.2.2.2.2.2.2
    push_cast at this; exact this
  { δb := fun i => Noise18.dbq i
    δt := Noise18.dtq
    δ := Noise18.delq
    eF := Noise18.eFq
    η0 := ((638 / 10000000000000000 : ℚ) : ℝ)
    Dc_pos := by show (0 : ℕ) < 2 ^ 37; norm_num
    cells := by show r.wlo + 2 * 2 ^ 37 < r.whi; rw [lo, hi]; norm_num
    ne := cell_ne r (by rw [lo, hi]; norm_num) (by rw [hi]; norm_num [Moulin.P])
    ThM_le := by show r.whi ≤ Moulin.P; rw [hi]; norm_num [Moulin.P]
    P_ge := by show 3 ≤ Moulin.P; norm_num [Moulin.P]
    dig_le := fun i => by show Test.digits i ≤ 2 ^ 46; rw [hd]; exact (Noise18.c_dig i).2.1
    top_le := by show (th 11, th 12).2 ≤ (th 11, th 12).1 ∧ (th 11, th 12).1 ≤ 2 ^ 46; rw [ht]; norm_num [ct18]
    δb_nn := fun i => by exact_mod_cast (Noise18.c_dig i).2.2.1
    δt_nn := by norm_num [Noise18.dtq]
    δb_le := fun i => by exact_mod_cast (Noise18.c_dig i).2.2.2.1
    δt_le := by norm_num [Noise18.dtq]
    dig1 := fun i => (dig18 hl hd i).1
    dig0 := fun i => (dig18 hl hd i).2
    top := Noise18.top18 hl ht
    δ_lt := by norm_num [Noise18.delq]
    eF_lt := by norm_num [Noise18.eFq]
    δ_hi := by have := Noise18.rle Noise18.c_del.1; push_cast at this; exact this
    δ_lo := by have := Noise18.rle Noise18.c_del.2; push_cast at this; exact this
    rip := rip18 hl
    η_nn := by norm_num
    η_hi := by
      have := Noise18.rle C.1; push_cast at this
      unfold epsP; rw [hP]
      show (1 / ((16476570255361 : ℝ) - 1) * (84 / 5 * (62391 / 1000000)) + (1 / ((16476570255361 : ℝ) - 1) +
        (1 / ((16476570255361 : ℝ) - 1)) ^ 2) * (62391 / 1000000) ^ 2 / 2) / (1 - 1 / ((16476570255361 : ℝ) - 1)) ≤ ((638 / 10000000000000000 : ℚ) : ℝ)
      push_cast; exact this
    ρ_hi := by
      have := Noise18.rle C.2.1; push_cast at this
      have h2 := mul_le_mul_of_nonneg_left eη (show (0 : ℝ) ≤ (1 + Noise18.delq) * (1 + Noise18.eFq) by norm_num [Noise18.delq, Noise18.eFq])
      show _ ≤ 1 + 1 / 2 ^ 41
      push_cast at h2 ⊢
      linarith
    ρ_lo := by
      have := Noise18.rle C.2.2.1; push_cast at this
      have h1 : 1 - ((638 / 10000000000000000 : ℚ) : ℝ) ≤ Real.exp (-((638 / 10000000000000000 : ℚ) : ℝ)) := by
        have := Real.add_one_le_exp (-((638 / 10000000000000000 : ℚ) : ℝ)); linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (1 - Noise18.delq) * (1 - Noise18.eFq) by norm_num [Noise18.delq, Noise18.eFq])
      show 1 - 1 / 2 ^ 41 ≤ _
      push_cast at h2 ⊢
      linarith
    ρ0_lt := by show (1 / 2 ^ 41 : ℝ) < 1; norm_num
    Cp_eq := cp_eq _ _ _
    Smax_nn := by show (0 : ℝ) ≤ 9 * (62391 / 1000000); norm_num
    Smax_b := by unfold epsP; rw [hP]; show _ * (62391 / 1000000 : ℝ) ^ 2 / 2 ≤ 9 * (62391 / 1000000); norm_num
    Th_lo := by rw [hn, hT]; show 9 * (62391 / 1000000 : ℝ) * _ + _ ≤ _; unfold hU; norm_num
    Th_lo2 := by rw [hn, hT]; show (9 * (62391 / 1000000 : ℝ) + _) * _ + _ < _; unfold hU; norm_num
    ThM_hi := by rw [hn, hM]; show _ + (84 / 5 * (62391 / 1000000 : ℝ) + _) * _ < _; unfold WU; norm_num
    P_hi := by rw [hn, hP]; show _ + _ + (84 / 5 * (62391 / 1000000 : ℝ) + _) * _ ≤ _; unfold WU hU; norm_num
    gb := by
      have := Noise18.rle C.2.2.2.1; push_cast at this
      unfold gcT
      exact (div_le_div₀ (mul_nonneg hCQ ((Real.exp_pos _).le.trans eT))
        (mul_le_mul hcid eT (Real.exp_pos _).le hCQ) hd0 (eLam18 hl)).trans this
    cb := by
      have := Noise18.rle C.2.2.2.2.1; push_cast at this
      have hdiff : 0 ≤ Real.exp (-((cst (62391 / 1000000) (989 / 1000) (1 / 2 ^ 41)).lam * (par r c s).Th)) -
          Real.exp (-((cst (62391 / 1000000) (989 / 1000) (1 / 2 ^ 41)).lam * (par r c s).ThM)) := by
        rw [sub_nonneg, hl, hT, hM]; exact Real.exp_le_exp.2 (by norm_num [Noise18.lamq])
      have hsub : 0 ≤ 1 / (Noise18.tay (Noise18.lamq * 1616696263796) : ℝ) - 1 / (Noise18.tayU (Noise18.lamq * 10192341052131 / 4) : ℝ) ^ 4 := by
        linarith
      unfold gsup
      exact (mul_le_mul (div_le_div₀ (mul_nonneg hCQ hsub) (mul_le_mul hcid (by linarith) hdiff hCQ) hd0 (eLam18 hl))
        hS (Real.exp_pos _).le (div_nonneg (mul_nonneg hCQ hsub) hd0.le)).trans this
    cb_le := by show (989 / 1000 : ℝ) ≤ 1; norm_num }

include hv hd ht lo hi in
theorem tested (g₁ : r.sc1 = 6) (g₂ : r.sc2 = 24) (c₀ : r.cap0 = 181888) (c₁ : r.cap1 = 3184000000) (s : Pair) (hs : InRange s) (hp : Passes r s) :
    ∃ B, 0 < B ∧ B ≤ 0.0627 ∧ MoulinTracked.Rejection.Fair Moulin.Proof.Lines.Kit.src (Chain.test r s) B ∧ MoulinTracked.Rejection.Flat (Chain.test r s) 9409 := by
  have kb : 4 * (49 * ((r.sc1 : ℝ) ^ 2 * r.cap0) + 2 * √(1250 * ((r.sc1 : ℝ) ^ 4 * r.cap1))) ≤
      (62391 / 1000000 : ℝ) ^ 2 * Moulin.Proof.Lines.Kit.src.variance := by
    rw [hv, g₁, c₀, c₁]
    have hs : √(1250 * (((6 : ℕ) : ℝ) ^ 4 * (3184000000 : ℕ))) ≤ 71819774435736012 / 10 ^ 9 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    refine le_trans (by gcongr) (?_ : 4 * (49 * (((6 : ℕ) : ℝ) ^ 2 * (181888 : ℕ)) + 2 * (71819774435736012 / 10 ^ 9)) ≤ _)
    norm_num
  have G (c : Chal) := lemG (gateNum hv hd ht lo hi c s) (keyB r 4 (by rw [g₁]; decide) (by rw [g₁, g₂]) hp c kb) (.inl 0) (shifted c s)
    ((PMF.mem_support_pure_iff _ _).2 rfl) trivial
  refine ⟨62391 / 1000000, by norm_num, by norm_num, fair_of_gate r s (by norm_num) le_rfl le_rfl (.inl 0) G,
    flat_of r s hs (by rw [g₁, g₂]; decide) ?_⟩
  rw [g₂, show (9409 : ℝ≥0∞) = ENNReal.ofReal 9409 by simp]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ pm_pos, show (Moulin.P : ℝ) = 16476570255361 from by norm_cast]
  norm_num
end Block.Wide
