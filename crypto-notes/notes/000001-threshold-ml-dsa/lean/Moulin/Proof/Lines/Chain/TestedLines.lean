import Moulin.Proof.Lines.Chain.GateMain
import Moulin.Proof.Lines.Noise.Deviation18
import Moulin.Proof.Lines.Noise.Deviation35
import Moulin.Proof.Window.GateMain
open Common Moulin.Proof.Lines.Noise18 Moulin.Proof.Lines.Noise35
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.OnLines]
noncomputable section
set_option maxRecDepth 20000
namespace Moulin.Proof.Lines.Test
open Classical Finset Shared.Games
open Shared.Gauss (Chal)
open Moulin.Proof.Window Moulin.Proof.Renyi.Ad
open scoped ENNReal

section P18
variable (hv : OnLines.variance = 477308375200) (hth : OnLines.th = ![35171180431874, 35157988778625, 35131605498088, 35078839144703, 34973308099424, 34762259299995, 34340268004762,
        33497135030854, 31817640115096, 28512002006738, 22302893581649, 14593915081228, 2585452528077])
  (hw : OnLines.win = (1348691429588, 10692616742653))

lemma cert18 : (1 / (16476570255361 - 1) * (84 / 5 * (51993 / 1000000)) + (1 / (16476570255361 - 1) + (1 / (16476570255361 - 1)) ^ 2) *
      (51993 / 1000000) ^ 2 / 2) / (1 - 1 / (16476570255361 - 1)) ≤ (531 / 10000000000000000 : ℚ) ∧
    (1 + Noise18.delq) * (1 + Noise18.eFq) * (1 + (531 / 10000000000000000) + (531 / 10000000000000000) ^ 2) ≤ 1 + 1 / 2 ^ 41 ∧
    1 - 1 / 2 ^ 41 ≤ (1 - Noise18.delq) * (1 - Noise18.eFq) * (1 - (531 / 10000000000000000)) ∧
    Noise18.cidq * (1 / Noise18.tay (Noise18.lamq * 1348691429588)) / (Noise18.lamq / (1 + Noise18.lamq)) ≤ (1 - Noise18.delq) * (1 - Noise18.eFq) * (369 / 500) ∧
    Noise18.cidq * (1 / Noise18.tay (Noise18.lamq * 1348691429588) - 1 / Noise18.tayU (Noise18.lamq * 10692616742653 / 4) ^ 4) / (Noise18.lamq / (1 + Noise18.lamq)) *
      Noise18.tayU (9 * (51993 / 1000000)) ≤ 989 / 1000 ∧
    0 < Noise18.tay (Noise18.lamq * 1348691429588) ∧ 0 ≤ Noise18.lamq * 1348691429588 ∧ 0 ≤ Noise18.lamq * 10692616742653 / 4 ∧
    Noise18.lamq * 10692616742653 / 4 ≤ 1 ∧ 0 ≤ 9 * (51993 / 1000000 : ℚ) ∧ 9 * (51993 / 1000000 : ℚ) ≤ 1 := by decide +kernel

include hth in
theorem digits18 : digits = cv18 := by
  funext i
  show OnLines.th (i.castLE (by decide)) = _
  rw [hth]; fin_cases i <;> rfl
include hth in
theorem top18 : ((th 11, th 12) : ℕ × ℕ) = ct18 := by
  show (OnLines.th 11, OnLines.th 12) = _
  rw [hth]; rfl
include hv in
theorem lam18 (b cb r0 : ℝ) : (cst b cb r0).lam = Noise18.lamq := by
  show 1 / (6 * ((OnLines.variance : ℕ) : ℝ)) = _
  rw [hv]; norm_num [Noise18.lamq]
include hv in
theorem nat18 (b cb r0 : ℝ) : (cst b cb r0).nat = 2863850251200 := by
  show 6 * ((OnLines.variance : ℕ) : ℝ) = _
  rw [hv]; norm_num
include hw in
theorem wlo18 (cls : Class) : cls.row.wlo = 1348691429588 := by show OnLines.win.1 = _; rw [hw]
include hw in
theorem whi18 (cls : Class) : cls.row.whi = 10692616742653 := by show OnLines.win.2 = _; rw [hw]

noncomputable def gateNum18 (cls : Class) (c : Chal) (s : Pair) :
    GateNum (par cls.row c s) (cst (51993 / 1000000) (989 / 1000) (1 / 2 ^ 41)) :=
  have hl := lam18 hv (51993 / 1000000) (989 / 1000) (1 / 2 ^ 41)
  have hn := nat18 hv (51993 / 1000000) (989 / 1000) (1 / 2 ^ 41)
  have hP : ((ty.Pm : ℕ) : ℝ) = 16476570255361 := by norm_cast
  have hT : (((par cls.row c s).Th : ℕ) : ℝ) = 1348691429588 := by show ((cls.row.wlo : ℕ) : ℝ) = _; rw [wlo18 hw]; norm_num
  have hM : (((par cls.row c s).ThM : ℕ) : ℝ) = 10692616742653 := by show ((cls.row.whi : ℕ) : ℝ) = _; rw [whi18 hw]; norm_num
  have C := cert18
  have eT : Real.exp (-((cst (51993 / 1000000) (989 / 1000) (1 / 2 ^ 41)).lam * (par cls.row c s).Th)) ≤
      1 / (Noise18.tay (Noise18.lamq * 1348691429588) : ℝ) := by
    have := Noise18.expneg_le (x := Noise18.lamq * 1348691429588) C.2.2.2.2.2.2.1 C.2.2.2.2.2.1
    rw [hl, hT]; push_cast at this; exact this
  have eM : 1 / (Noise18.tayU (Noise18.lamq * 10692616742653 / 4) : ℝ) ^ 4 ≤
      Real.exp (-((cst (51993 / 1000000) (989 / 1000) (1 / 2 ^ 41)).lam * (par cls.row c s).ThM)) := by
    have := Noise18.le_expneg (x := Noise18.lamq * 10692616742653) C.2.2.2.2.2.2.2.1 C.2.2.2.2.2.2.2.2.1
    rw [hl, hM]; push_cast at this; exact this
  have eη : Real.exp ((531 / 10000000000000000 : ℚ) : ℝ) ≤ 1 + ((531 / 10000000000000000 : ℚ) : ℝ) + ((531 / 10000000000000000 : ℚ) : ℝ) ^ 2 := by
    have h0 : (0 : ℝ) ≤ ((531 / 10000000000000000 : ℚ) : ℝ) := by norm_num
    have := Real.exp_bound' h0 (by norm_num) (n := 2) (by norm_num)
    simp [Finset.sum_range_succ] at this; nlinarith
  have hd0 : (0 : ℝ) < (Noise18.lamq : ℝ) / (1 + Noise18.lamq) := by norm_num [Noise18.lamq]
  have hCQ : (0 : ℝ) ≤ Noise18.cidq := by norm_num [Noise18.cidq]
  have hcid : (cst (51993 / 1000000) (989 / 1000) (1 / 2 ^ 41)).Cp ≤ Noise18.cidq := (cp_eq _ _ _).trans_le (cid18 hl)
  have hS : Real.exp (cst (51993 / 1000000) (989 / 1000) (1 / 2 ^ 41)).Smax ≤ (Noise18.tayU (9 * (51993 / 1000000)) : ℝ) := by
    have := Noise18.le_tayU C.2.2.2.2.2.2.2.2.2.1 C.2.2.2.2.2.2.2.2.2.2
    push_cast at this; exact this
  { δb := fun i => Noise18.dbq i
    δt := Noise18.dtq
    δ := Noise18.delq
    eF := Noise18.eFq
    η0 := ((531 / 10000000000000000 : ℚ) : ℝ)
    Dc_pos := by show (0 : ℕ) < 2 ^ 37; norm_num
    cells := by show cls.row.wlo + 2 * 2 ^ 37 < cls.row.whi; rw [wlo18 hw, whi18 hw]; norm_num
    ne := cell_ne cls.row (by rw [wlo18 hw, whi18 hw]; norm_num) (by rw [whi18 hw]; norm_num [P])
    ThM_le := by show cls.row.whi ≤ P; rw [whi18 hw]; norm_num [P]
    P_ge := by show 3 ≤ P; norm_num [P]
    dig_le := fun i => by show digits i ≤ 2 ^ 46; rw [digits18 hth]; exact (Noise18.c_dig i).2.1
    top_le := by show (th 11, th 12).2 ≤ (th 11, th 12).1 ∧ (th 11, th 12).1 ≤ 2 ^ 46; rw [top18 hth]; norm_num [ct18]
    δb_nn := fun i => by exact_mod_cast (Noise18.c_dig i).2.2.1
    δt_nn := by norm_num [Noise18.dtq]
    δb_le := fun i => by exact_mod_cast (Noise18.c_dig i).2.2.2.1
    δt_le := by norm_num [Noise18.dtq]
    dig1 := fun i => (dig18 hl (digits18 hth) i).1
    dig0 := fun i => (dig18 hl (digits18 hth) i).2
    top := Noise18.top18 hl (top18 hth)
    δ_lt := by norm_num [Noise18.delq]
    eF_lt := by norm_num [Noise18.eFq]
    δ_hi := by have := Noise18.rle Noise18.c_del.1; push_cast at this; exact this
    δ_lo := by have := Noise18.rle Noise18.c_del.2; push_cast at this; exact this
    rip := rip18 hl
    η_nn := by norm_num
    η_hi := by
      have := Noise18.rle C.1; push_cast at this
      unfold epsP; rw [hP]
      show (1 / ((16476570255361 : ℝ) - 1) * (84 / 5 * (51993 / 1000000)) + (1 / ((16476570255361 : ℝ) - 1) +
        (1 / ((16476570255361 : ℝ) - 1)) ^ 2) * (51993 / 1000000) ^ 2 / 2) / (1 - 1 / ((16476570255361 : ℝ) - 1)) ≤ ((531 / 10000000000000000 : ℚ) : ℝ)
      push_cast; exact this
    ρ_hi := by
      have := Noise18.rle C.2.1; push_cast at this
      have h2 := mul_le_mul_of_nonneg_left eη (show (0 : ℝ) ≤ (1 + Noise18.delq) * (1 + Noise18.eFq) by norm_num [Noise18.delq, Noise18.eFq])
      show _ ≤ 1 + 1 / 2 ^ 41
      push_cast at h2 ⊢
      linarith
    ρ_lo := by
      have := Noise18.rle C.2.2.1; push_cast at this
      have h1 : 1 - ((531 / 10000000000000000 : ℚ) : ℝ) ≤ Real.exp (-((531 / 10000000000000000 : ℚ) : ℝ)) := by
        have := Real.add_one_le_exp (-((531 / 10000000000000000 : ℚ) : ℝ)); linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (1 - Noise18.delq) * (1 - Noise18.eFq) by norm_num [Noise18.delq, Noise18.eFq])
      show 1 - 1 / 2 ^ 41 ≤ _
      push_cast at h2 ⊢
      linarith
    ρ0_lt := by show (1 / 2 ^ 41 : ℝ) < 1; norm_num
    Cp_eq := cp_eq _ _ _
    Smax_nn := by show (0 : ℝ) ≤ 9 * (51993 / 1000000); norm_num
    Smax_b := by unfold epsP; rw [hP]; show _ * (51993 / 1000000 : ℝ) ^ 2 / 2 ≤ 9 * (51993 / 1000000); norm_num
    Th_lo := by rw [hn, hT]; show 9 * (51993 / 1000000 : ℝ) * _ + _ ≤ _; unfold hU; norm_num
    Th_lo2 := by rw [hn, hT]; show (9 * (51993 / 1000000 : ℝ) + _) * _ + _ < _; unfold hU; norm_num
    ThM_hi := by rw [hn, hM]; show _ + (84 / 5 * (51993 / 1000000 : ℝ) + _) * _ < _; unfold WU; norm_num
    P_hi := by rw [hn, hP]; show _ + _ + (84 / 5 * (51993 / 1000000 : ℝ) + _) * _ ≤ _; unfold WU hU; norm_num
    gb := by
      have := Noise18.rle C.2.2.2.1; push_cast at this
      unfold gcT
      exact (div_le_div₀ (mul_nonneg hCQ ((Real.exp_pos _).le.trans eT))
        (mul_le_mul hcid eT (Real.exp_pos _).le hCQ) hd0 (eLam18 hl)).trans this
    cb := by
      have := Noise18.rle C.2.2.2.2.1; push_cast at this
      have hdiff : 0 ≤ Real.exp (-((cst (51993 / 1000000) (989 / 1000) (1 / 2 ^ 41)).lam * (par cls.row c s).Th)) -
          Real.exp (-((cst (51993 / 1000000) (989 / 1000) (1 / 2 ^ 41)).lam * (par cls.row c s).ThM)) := by
        rw [sub_nonneg, hl, hT, hM]; exact Real.exp_le_exp.2 (by norm_num [Noise18.lamq])
      have hsub : 0 ≤ 1 / (Noise18.tay (Noise18.lamq * 1348691429588) : ℝ) - 1 / (Noise18.tayU (Noise18.lamq * 10692616742653 / 4) : ℝ) ^ 4 := by
        linarith
      unfold gsup
      exact (mul_le_mul (div_le_div₀ (mul_nonneg hCQ hsub) (mul_le_mul hcid (by linarith) hdiff hCQ) hd0 (eLam18 hl))
        hS (Real.exp_pos _).le (div_nonneg (mul_nonneg hCQ hsub) hd0.le)).trans this
    cb_le := by show (989 / 1000 : ℝ) ≤ 1; norm_num }

include hv hth hw in
theorem tested18 {B0 : ℝ} {D : ℝ≥0∞} (hB : (51993 / 1000000 : ℝ) ≤ B0) (hD : (7841 : ℝ≥0∞) ≤ D) :
    ∀ (cls : Class) s, InRange s → Passes cls.row s → ∃ B, 0 < B ∧ B ≤ B0 ∧
      MoulinTracked.Rejection.Fair Kit.src (Chain.test cls.row s) B ∧ MoulinTracked.Rejection.Flat (Chain.test cls.row s) D := by
  intro cls s hs hp
  have kb : 4 * (49 * ((cls.row.sc1 : ℝ) ^ 2 * cls.row.cap0) + 2 * √(1250 * ((cls.row.sc1 : ℝ) ^ 4 * cls.row.cap1))) ≤
      (51993 / 1000000 : ℝ) ^ 2 * Kit.src.variance := by
    show 4 * (49 * (((5 : ℕ) : ℝ) ^ 2 * (181888 : ℕ)) + 2 * √(1250 * (((5 : ℕ) : ℝ) ^ 4 * (3184000000 : ℕ)))) ≤
      (51993 / 1000000 : ℝ) ^ 2 * ((OnLines.variance : ℕ) : ℝ)
    rw [hv]
    have hs : √(1250 * (((5 : ℕ) : ℝ) ^ 4 * (3184000000 : ℕ))) ≤ 49874843358150009 / 10 ^ 9 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    refine le_trans (by gcongr) (?_ : 4 * (49 * (((5 : ℕ) : ℝ) ^ 2 * (181888 : ℕ)) + 2 * (49874843358150009 / 10 ^ 9)) ≤ _)
    norm_num
  have G (c : Chal) := lemG (gateNum18 hv hth hw cls c s) (keyB cls.row 4 (by show (5 : ℕ) ≠ 0; decide) rfl hp c kb) (.inl 0) (shifted c s)
    ((PMF.mem_support_pure_iff _ _).2 rfl) trivial
  refine ⟨51993 / 1000000, by norm_num, hB, fair_of_gate cls.row s (by norm_num) le_rfl le_rfl (.inl 0) G,
    flat_of cls.row s hs (by show (5 : ℕ) ≤ 20; decide) (le_trans ?_ hD)⟩
  show ENNReal.ofReal (2 * ((20 : ℕ) : ℝ) * 196 / (1 - 1 / (P : ℝ))) ≤ _
  rw [show (7841 : ℝ≥0∞) = ENNReal.ofReal 7841 by simp]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ pm_pos, show (P : ℝ) = 16476570255361 from by norm_cast]
  norm_num

end P18

section P35
variable (hv : OnLines.variance = 435109509120) (hth : OnLines.th = ![35169901046125, 35155430008313, 35126487966962, 35068604158426, 34952838734651, 34721325432219, 34258439147933,
        33333787853718, 31493414357675, 27882808206866, 21184173587000, 12685793914977, 1985080093353])
  (hw : OnLines.win = (1288059903825, 10805795590743))

lemma cert35 : (1 / (16476570255361 - 1) * (84 / 5 * (54455 / 1000000)) + (1 / (16476570255361 - 1) + (1 / (16476570255361 - 1)) ^ 2) *
      (54455 / 1000000) ^ 2 / 2) / (1 - 1 / (16476570255361 - 1)) ≤ (2781 / 50000000000000000 : ℚ) ∧
    (1 + Noise35.delq) * (1 + Noise35.eFq) * (1 + (2781 / 50000000000000000) + (2781 / 50000000000000000) ^ 2) ≤ 1 + 1 / 2 ^ 41 ∧
    1 - 1 / 2 ^ 41 ≤ (1 - Noise35.delq) * (1 - Noise35.eFq) * (1 - (2781 / 50000000000000000)) ∧
    Noise35.cidq * (1 / Noise35.tay (Noise35.lamq * 1288059903825)) / (Noise35.lamq / (1 + Noise35.lamq)) ≤ (1 - Noise35.delq) * (1 - Noise35.eFq) * (369 / 500) ∧
    Noise35.cidq * (1 / Noise35.tay (Noise35.lamq * 1288059903825) - 1 / Noise35.tayU (Noise35.lamq * 10805795590743 / 8) ^ 8) / (Noise35.lamq / (1 + Noise35.lamq)) *
      Noise35.tayU (9 * (54455 / 1000000)) ≤ 989 / 1000 ∧
    0 < Noise35.tay (Noise35.lamq * 1288059903825) ∧ 0 ≤ Noise35.lamq * 1288059903825 ∧ 0 ≤ Noise35.lamq * 10805795590743 / 8 ∧
    Noise35.lamq * 10805795590743 / 8 ≤ 1 ∧ 0 ≤ 9 * (54455 / 1000000 : ℚ) ∧ 9 * (54455 / 1000000 : ℚ) ≤ 1 := by decide +kernel

include hth in
theorem digits35 : digits = cv35 := by
  funext i
  show OnLines.th (i.castLE (by decide)) = _
  rw [hth]; fin_cases i <;> rfl
include hth in
theorem top35 : ((th 11, th 12) : ℕ × ℕ) = ct35 := by
  show (OnLines.th 11, OnLines.th 12) = _
  rw [hth]; rfl
include hv in
theorem lam35 (b cb r0 : ℝ) : (cst b cb r0).lam = Noise35.lamq := by
  show 1 / (6 * ((OnLines.variance : ℕ) : ℝ)) = _
  rw [hv]; norm_num [Noise35.lamq]
include hv in
theorem nat35 (b cb r0 : ℝ) : (cst b cb r0).nat = 2610657054720 := by
  show 6 * ((OnLines.variance : ℕ) : ℝ) = _
  rw [hv]; norm_num
include hw in
theorem wlo35 (cls : Class) : cls.row.wlo = 1288059903825 := by show OnLines.win.1 = _; rw [hw]
include hw in
theorem whi35 (cls : Class) : cls.row.whi = 10805795590743 := by show OnLines.win.2 = _; rw [hw]

noncomputable def gateNum35 (cls : Class) (c : Chal) (s : Pair) :
    GateNum (par cls.row c s) (cst (54455 / 1000000) (989 / 1000) (1 / 2 ^ 41)) :=
  have hl := lam35 hv (54455 / 1000000) (989 / 1000) (1 / 2 ^ 41)
  have hn := nat35 hv (54455 / 1000000) (989 / 1000) (1 / 2 ^ 41)
  have hP : ((ty.Pm : ℕ) : ℝ) = 16476570255361 := by norm_cast
  have hT : (((par cls.row c s).Th : ℕ) : ℝ) = 1288059903825 := by show ((cls.row.wlo : ℕ) : ℝ) = _; rw [wlo35 hw]; norm_num
  have hM : (((par cls.row c s).ThM : ℕ) : ℝ) = 10805795590743 := by show ((cls.row.whi : ℕ) : ℝ) = _; rw [whi35 hw]; norm_num
  have C := cert35
  have eT : Real.exp (-((cst (54455 / 1000000) (989 / 1000) (1 / 2 ^ 41)).lam * (par cls.row c s).Th)) ≤
      1 / (Noise35.tay (Noise35.lamq * 1288059903825) : ℝ) := by
    have := Noise35.expneg_le (x := Noise35.lamq * 1288059903825) C.2.2.2.2.2.2.1 C.2.2.2.2.2.1
    rw [hl, hT]; push_cast at this; exact this
  have eM : 1 / (Noise35.tayU (Noise35.lamq * 10805795590743 / 8) : ℝ) ^ 8 ≤
      Real.exp (-((cst (54455 / 1000000) (989 / 1000) (1 / 2 ^ 41)).lam * (par cls.row c s).ThM)) := by
    have := Noise35.le_expneg (x := Noise35.lamq * 10805795590743) C.2.2.2.2.2.2.2.1 C.2.2.2.2.2.2.2.2.1
    rw [hl, hM]; push_cast at this; exact this
  have eη : Real.exp ((2781 / 50000000000000000 : ℚ) : ℝ) ≤ 1 + ((2781 / 50000000000000000 : ℚ) : ℝ) + ((2781 / 50000000000000000 : ℚ) : ℝ) ^ 2 := by
    have h0 : (0 : ℝ) ≤ ((2781 / 50000000000000000 : ℚ) : ℝ) := by norm_num
    have := Real.exp_bound' h0 (by norm_num) (n := 2) (by norm_num)
    simp [Finset.sum_range_succ] at this; nlinarith
  have hd0 : (0 : ℝ) < (Noise35.lamq : ℝ) / (1 + Noise35.lamq) := by norm_num [Noise35.lamq]
  have hCQ : (0 : ℝ) ≤ Noise35.cidq := by norm_num [Noise35.cidq]
  have hcid : (cst (54455 / 1000000) (989 / 1000) (1 / 2 ^ 41)).Cp ≤ Noise35.cidq := (cp_eq _ _ _).trans_le (cid35 hl)
  have hS : Real.exp (cst (54455 / 1000000) (989 / 1000) (1 / 2 ^ 41)).Smax ≤ (Noise35.tayU (9 * (54455 / 1000000)) : ℝ) := by
    have := Noise35.le_tayU C.2.2.2.2.2.2.2.2.2.1 C.2.2.2.2.2.2.2.2.2.2
    push_cast at this; exact this
  { δb := fun i => Noise35.dbq i
    δt := Noise35.dtq
    δ := Noise35.delq
    eF := Noise35.eFq
    η0 := ((2781 / 50000000000000000 : ℚ) : ℝ)
    Dc_pos := by show (0 : ℕ) < 2 ^ 37; norm_num
    cells := by show cls.row.wlo + 2 * 2 ^ 37 < cls.row.whi; rw [wlo35 hw, whi35 hw]; norm_num
    ne := cell_ne cls.row (by rw [wlo35 hw, whi35 hw]; norm_num) (by rw [whi35 hw]; norm_num [P])
    ThM_le := by show cls.row.whi ≤ P; rw [whi35 hw]; norm_num [P]
    P_ge := by show 3 ≤ P; norm_num [P]
    dig_le := fun i => by show digits i ≤ 2 ^ 46; rw [digits35 hth]; exact (Noise35.c_dig i).2.1
    top_le := by show (th 11, th 12).2 ≤ (th 11, th 12).1 ∧ (th 11, th 12).1 ≤ 2 ^ 46; rw [top35 hth]; norm_num [ct35]
    δb_nn := fun i => by exact_mod_cast (Noise35.c_dig i).2.2.1
    δt_nn := by norm_num [Noise35.dtq]
    δb_le := fun i => by exact_mod_cast (Noise35.c_dig i).2.2.2.1
    δt_le := by norm_num [Noise35.dtq]
    dig1 := fun i => (dig35 hl (digits35 hth) i).1
    dig0 := fun i => (dig35 hl (digits35 hth) i).2
    top := Noise35.top35 hl (top35 hth)
    δ_lt := by norm_num [Noise35.delq]
    eF_lt := by norm_num [Noise35.eFq]
    δ_hi := by have := Noise35.rle Noise35.c_del.1; push_cast at this; exact this
    δ_lo := by have := Noise35.rle Noise35.c_del.2; push_cast at this; exact this
    rip := rip35 hl
    η_nn := by norm_num
    η_hi := by
      have := Noise35.rle C.1; push_cast at this
      unfold epsP; rw [hP]
      show (1 / ((16476570255361 : ℝ) - 1) * (84 / 5 * (54455 / 1000000)) + (1 / ((16476570255361 : ℝ) - 1) +
        (1 / ((16476570255361 : ℝ) - 1)) ^ 2) * (54455 / 1000000) ^ 2 / 2) / (1 - 1 / ((16476570255361 : ℝ) - 1)) ≤ ((2781 / 50000000000000000 : ℚ) : ℝ)
      push_cast; exact this
    ρ_hi := by
      have := Noise35.rle C.2.1; push_cast at this
      have h2 := mul_le_mul_of_nonneg_left eη (show (0 : ℝ) ≤ (1 + Noise35.delq) * (1 + Noise35.eFq) by norm_num [Noise35.delq, Noise35.eFq])
      show _ ≤ 1 + 1 / 2 ^ 41
      push_cast at h2 ⊢
      linarith
    ρ_lo := by
      have := Noise35.rle C.2.2.1; push_cast at this
      have h1 : 1 - ((2781 / 50000000000000000 : ℚ) : ℝ) ≤ Real.exp (-((2781 / 50000000000000000 : ℚ) : ℝ)) := by
        have := Real.add_one_le_exp (-((2781 / 50000000000000000 : ℚ) : ℝ)); linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (1 - Noise35.delq) * (1 - Noise35.eFq) by norm_num [Noise35.delq, Noise35.eFq])
      show 1 - 1 / 2 ^ 41 ≤ _
      push_cast at h2 ⊢
      linarith
    ρ0_lt := by show (1 / 2 ^ 41 : ℝ) < 1; norm_num
    Cp_eq := cp_eq _ _ _
    Smax_nn := by show (0 : ℝ) ≤ 9 * (54455 / 1000000); norm_num
    Smax_b := by unfold epsP; rw [hP]; show _ * (54455 / 1000000 : ℝ) ^ 2 / 2 ≤ 9 * (54455 / 1000000); norm_num
    Th_lo := by rw [hn, hT]; show 9 * (54455 / 1000000 : ℝ) * _ + _ ≤ _; unfold hU; norm_num
    Th_lo2 := by rw [hn, hT]; show (9 * (54455 / 1000000 : ℝ) + _) * _ + _ < _; unfold hU; norm_num
    ThM_hi := by rw [hn, hM]; show _ + (84 / 5 * (54455 / 1000000 : ℝ) + _) * _ < _; unfold WU; norm_num
    P_hi := by rw [hn, hP]; show _ + _ + (84 / 5 * (54455 / 1000000 : ℝ) + _) * _ ≤ _; unfold WU hU; norm_num
    gb := by
      have := Noise35.rle C.2.2.2.1; push_cast at this
      unfold gcT
      exact (div_le_div₀ (mul_nonneg hCQ ((Real.exp_pos _).le.trans eT))
        (mul_le_mul hcid eT (Real.exp_pos _).le hCQ) hd0 (eLam35 hl)).trans this
    cb := by
      have := Noise35.rle C.2.2.2.2.1; push_cast at this
      have hdiff : 0 ≤ Real.exp (-((cst (54455 / 1000000) (989 / 1000) (1 / 2 ^ 41)).lam * (par cls.row c s).Th)) -
          Real.exp (-((cst (54455 / 1000000) (989 / 1000) (1 / 2 ^ 41)).lam * (par cls.row c s).ThM)) := by
        rw [sub_nonneg, hl, hT, hM]; exact Real.exp_le_exp.2 (by norm_num [Noise35.lamq])
      have hsub : 0 ≤ 1 / (Noise35.tay (Noise35.lamq * 1288059903825) : ℝ) - 1 / (Noise35.tayU (Noise35.lamq * 10805795590743 / 8) : ℝ) ^ 8 := by
        linarith
      unfold gsup
      exact (mul_le_mul (div_le_div₀ (mul_nonneg hCQ hsub) (mul_le_mul hcid (by linarith) hdiff hCQ) hd0 (eLam35 hl))
        hS (Real.exp_pos _).le (div_nonneg (mul_nonneg hCQ hsub) hd0.le)).trans this
    cb_le := by show (989 / 1000 : ℝ) ≤ 1; norm_num }

include hv hth hw in
theorem tested35 {B0 : ℝ} {D : ℝ≥0∞} (hB : (54455 / 1000000 : ℝ) ≤ B0) (hD : (7841 : ℝ≥0∞) ≤ D) :
    ∀ (cls : Class) s, InRange s → Passes cls.row s → ∃ B, 0 < B ∧ B ≤ B0 ∧
      MoulinTracked.Rejection.Fair Kit.src (Chain.test cls.row s) B ∧ MoulinTracked.Rejection.Flat (Chain.test cls.row s) D := by
  intro cls s hs hp
  have kb : 4 * (49 * ((cls.row.sc1 : ℝ) ^ 2 * cls.row.cap0) + 2 * √(1250 * ((cls.row.sc1 : ℝ) ^ 4 * cls.row.cap1))) ≤
      (54455 / 1000000 : ℝ) ^ 2 * Kit.src.variance := by
    show 4 * (49 * (((5 : ℕ) : ℝ) ^ 2 * (181888 : ℕ)) + 2 * √(1250 * (((5 : ℕ) : ℝ) ^ 4 * (3184000000 : ℕ)))) ≤
      (54455 / 1000000 : ℝ) ^ 2 * ((OnLines.variance : ℕ) : ℝ)
    rw [hv]
    have hs : √(1250 * (((5 : ℕ) : ℝ) ^ 4 * (3184000000 : ℕ))) ≤ 49874843358150009 / 10 ^ 9 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    refine le_trans (by gcongr) (?_ : 4 * (49 * (((5 : ℕ) : ℝ) ^ 2 * (181888 : ℕ)) + 2 * (49874843358150009 / 10 ^ 9)) ≤ _)
    norm_num
  have G (c : Chal) := lemG (gateNum35 hv hth hw cls c s) (keyB cls.row 4 (by show (5 : ℕ) ≠ 0; decide) rfl hp c kb) (.inl 0) (shifted c s)
    ((PMF.mem_support_pure_iff _ _).2 rfl) trivial
  refine ⟨54455 / 1000000, by norm_num, hB, fair_of_gate cls.row s (by norm_num) le_rfl le_rfl (.inl 0) G,
    flat_of cls.row s hs (by show (5 : ℕ) ≤ 20; decide) (le_trans ?_ hD)⟩
  show ENNReal.ofReal (2 * ((20 : ℕ) : ℝ) * 196 / (1 - 1 / (P : ℝ))) ≤ _
  rw [show (7841 : ℝ≥0∞) = ENNReal.ofReal 7841 by simp]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_le_iff₀ pm_pos, show (P : ℝ) = 16476570255361 from by norm_cast]
  norm_num

end P35

theorem tested_lines {B0 : ℝ} {D : ℝ≥0∞} (hB : (54455 / 1000000 : ℝ) ≤ B0) (hD : (7841 : ℝ≥0∞) ≤ D) :
    ∀ (cls : Class) s, InRange s → Passes cls.row s → ∃ B, 0 < B ∧ B ≤ B0 ∧
      MoulinTracked.Rejection.Fair Kit.src (Chain.test cls.row s) B ∧ MoulinTracked.Rejection.Flat (Chain.test cls.row s) D := by
  rcases OnLines.known with ⟨-, hv, -, hth, hw, -⟩ | ⟨-, hv, -, hth, hw, -⟩
  · exact tested18 hv hth hw (le_trans (by norm_num) hB) hD
  · exact tested35 hv hth hw hB hD

theorem lines_tested (L : Chain.Constants) (hB : (54455 / 1000000 : ℝ) ≤ L.B0) (hD : (7841 : ℝ≥0∞) ≤ L.D) : Chain.Tested L :=
  tested_lines hB hD

end Moulin.Proof.Lines.Test
