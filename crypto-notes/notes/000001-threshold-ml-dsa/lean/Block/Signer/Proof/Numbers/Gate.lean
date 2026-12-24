import Block.Proof.Wide.Gate
/-! # The test is fair, for any window and bound that meet a certificate -/
noncomputable section
namespace BlockSigner.Gate
open Common Moulin Classical Finset Shared.Games
open Moulin.Proof.Lines Moulin.Proof.Lines.Test Moulin.Proof.Lines.Noise18 Moulin.Proof.Window Moulin.Proof.Renyi.Ad
open Shared.Gauss (Chal)
open Block.Wide (lam nat)
open scoped ENNReal
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false

structure Cert (lo hi : ℕ) (b η : ℚ) : Prop where
  c1 : (1 / (16476570255361 - 1) * (84 / 5 * b) + (1 / (16476570255361 - 1) + (1 / (16476570255361 - 1)) ^ 2) * b ^ 2 / 2) /
    (1 - 1 / (16476570255361 - 1)) ≤ η
  c2 : (1 + Noise18.delq) * (1 + Noise18.eFq) * (1 + η + η ^ 2) ≤ 1 + 1 / 2 ^ 41
  c3 : 1 - 1 / 2 ^ 41 ≤ (1 - Noise18.delq) * (1 - Noise18.eFq) * (1 - η)
  c4 : Noise18.cidq * (1 / Noise18.tay (Noise18.lamq * lo)) / (Noise18.lamq / (1 + Noise18.lamq)) ≤
    (1 - Noise18.delq) * (1 - Noise18.eFq) * (369 / 500)
  c5 : Noise18.cidq * (1 / Noise18.tay (Noise18.lamq * lo) - 1 / Noise18.tayU (Noise18.lamq * hi / 4) ^ 4) /
    (Noise18.lamq / (1 + Noise18.lamq)) * Noise18.tayU (9 * b) ≤ 989 / 1000
  c6 : 0 < Noise18.tay (Noise18.lamq * lo)
  c7 : Noise18.lamq * hi / 4 ≤ 1
  b0 : 0 < b
  b1 : 9 * b ≤ 1
  η0 : 0 ≤ η
  η1 : η ≤ 1
  w1 : lo + 2 * 2 ^ 37 < hi
  w2 : hi + 2 ^ 37 ≤ 16476570255361
  t1 : (9 * b + η) * 2863850251200 + 4 * 2 ^ 31 < lo + 1
  t2 : 9 * b * 2863850251200 + 4 * 2 ^ 31 ≤ lo
  t3 : hi + (84 / 5 * b + η) * 2863850251200 < 3 * 2 ^ 42 + 1
  t4 : 3 * 2 ^ 42 + 4 * 2 ^ 31 + (84 / 5 * b + η) * 2863850251200 ≤ 16476570255361
theorem rlt {a b : ℚ} (h : a < b) : (a : ℝ) < b := by exact_mod_cast h

variable [Moulin.Proof.Lines.Kit] {r : Moulin.Proof.Lines.Row} (hv : Moulin.Proof.Lines.Kit.src.variance = 477308375200) (hd : Test.digits = cv18)
  (ht : ((th 11, th 12) : ℕ × ℕ) = ct18) {b η : ℚ} (C : Cert r.wlo r.whi b η)

theorem window (C : Cert r.wlo r.whi b η) : Real.exp (-((Noise18.lamq : ℝ) * r.wlo)) ≤ 1 / (Noise18.tay (Noise18.lamq * r.wlo) : ℝ) ∧
    1 / (Noise18.tayU (Noise18.lamq * r.whi / 4) : ℝ) ^ 4 ≤ Real.exp (-((Noise18.lamq : ℝ) * r.whi)) := by
  have l0 : (0 : ℚ) ≤ Noise18.lamq := by norm_num [Noise18.lamq]
  have a := Noise18.expneg_le (x := Noise18.lamq * r.wlo) (by positivity) C.c6
  have e := Noise18.le_expneg (x := Noise18.lamq * r.whi) (by positivity) C.c7
  push_cast at a e; exact ⟨a, e⟩

def gateNum (c : Chal) (s : Pair) : GateNum (par r c s) (cst b (989 / 1000) (1 / 2 ^ 41)) :=
  have hl := lam hv b (989 / 1000) (1 / 2 ^ 41)
  have hn := nat hv b (989 / 1000) (1 / 2 ^ 41)
  have hP : ((ty.Pm : ℕ) : ℝ) = 16476570255361 := by norm_cast
  have hT : (((par r c s).Th : ℕ) : ℝ) = r.wlo := rfl
  have hM : (((par r c s).ThM : ℕ) : ℝ) = r.whi := rfl
  have eT : Real.exp (-((cst b (989 / 1000) (1 / 2 ^ 41)).lam * (par r c s).Th)) ≤ 1 / (Noise18.tay (Noise18.lamq * r.wlo) : ℝ) := by
    rw [hl, hT]; exact (window C).1
  have eM : 1 / (Noise18.tayU (Noise18.lamq * r.whi / 4) : ℝ) ^ 4 ≤ Real.exp (-((cst b (989 / 1000) (1 / 2 ^ 41)).lam * (par r c s).ThM)) := by
    rw [hl, hM]; exact (window C).2
  have η0 : (0 : ℝ) ≤ η := by exact_mod_cast C.η0
  have b0 : (0 : ℝ) < b := by exact_mod_cast C.b0
  have b1 : 9 * (b : ℝ) ≤ 1 := by exact_mod_cast C.b1
  have eη : Real.exp η ≤ 1 + η + (η : ℝ) ^ 2 := by
    have := Real.exp_bound' η0 (by exact_mod_cast C.η1) (n := 2) (by norm_num)
    simp [Finset.sum_range_succ] at this; nlinarith
  have hd0 : (0 : ℝ) < (Noise18.lamq : ℝ) / (1 + Noise18.lamq) := by norm_num [Noise18.lamq]
  have hCQ : (0 : ℝ) ≤ Noise18.cidq := by norm_num [Noise18.cidq]
  have hcid : (cst b (989 / 1000) (1 / 2 ^ 41)).Cp ≤ Noise18.cidq := (cp_eq _ _ _).trans_le (cid18 hl)
  have hS : Real.exp (cst b (989 / 1000) (1 / 2 ^ 41)).Smax ≤ (Noise18.tayU (9 * b) : ℝ) := by
    have := Noise18.le_tayU (x := 9 * b) (by have := C.b0; positivity) C.b1
    push_cast at this; exact this
  { δb := fun i => Noise18.dbq i
    δt := Noise18.dtq
    δ := Noise18.delq
    eF := Noise18.eFq
    η0 := η
    Dc_pos := by show (0 : ℕ) < 2 ^ 37; norm_num
    cells := C.w1
    ne := cell_ne r C.w1 C.w2
    ThM_le := le_self_add.trans C.w2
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
    η_nn := η0
    η_hi := by
      have := Noise18.rle C.c1; push_cast at this
      unfold epsP; rw [hP]; exact this
    ρ_hi := by
      have := Noise18.rle C.c2; push_cast at this
      exact (mul_le_mul_of_nonneg_left eη (by norm_num [Noise18.delq, Noise18.eFq])).trans this
    ρ_lo := by
      have := Noise18.rle C.c3; push_cast at this
      have h1 : 1 - (η : ℝ) ≤ Real.exp (-η) := by have := Real.add_one_le_exp (-(η : ℝ)); linarith
      exact this.trans (mul_le_mul_of_nonneg_left h1 (by norm_num [Noise18.delq, Noise18.eFq]))
    ρ0_lt := by show (1 / 2 ^ 41 : ℝ) < 1; norm_num
    Cp_eq := cp_eq _ _ _
    Smax_nn := by show (0 : ℝ) ≤ 9 * b; positivity
    Smax_b := by unfold epsP; rw [hP]; show _ * (b : ℝ) ^ 2 / 2 ≤ 9 * b; nlinarith
    Th_lo := by have := Noise18.rle C.t2; push_cast at this; rw [hn, hT]; unfold hU; exact this
    Th_lo2 := by have := rlt C.t1; push_cast at this; rw [hn, hT]; unfold hU; exact this
    ThM_hi := by have := rlt C.t3; push_cast at this; rw [hn, hM]; unfold WU; exact this
    P_hi := by have := Noise18.rle C.t4; push_cast at this; rw [hn, hP]; unfold WU hU; exact this
    gb := by
      have := Noise18.rle C.c4; push_cast at this
      unfold gcT
      exact (div_le_div₀ (mul_nonneg hCQ ((Real.exp_pos _).le.trans eT))
        (mul_le_mul hcid eT (Real.exp_pos _).le hCQ) hd0 (eLam18 hl)).trans this
    cb := by
      have := Noise18.rle C.c5; push_cast at this
      have hdiff : 0 ≤ Real.exp (-((cst b (989 / 1000) (1 / 2 ^ 41)).lam * (par r c s).Th)) -
          Real.exp (-((cst b (989 / 1000) (1 / 2 ^ 41)).lam * (par r c s).ThM)) := by
        rw [sub_nonneg, hl, hT, hM]
        have : (r.wlo : ℝ) ≤ r.whi := Nat.cast_le.2 (le_self_add.trans C.w1.le)
        exact Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left this (by norm_num [Noise18.lamq])))
      have hsub : 0 ≤ 1 / (Noise18.tay (Noise18.lamq * r.wlo) : ℝ) - 1 / (Noise18.tayU (Noise18.lamq * r.whi / 4) : ℝ) ^ 4 := by
        linarith
      unfold gsup
      exact (mul_le_mul (div_le_div₀ (mul_nonneg hCQ hsub) (mul_le_mul hcid (by linarith) hdiff hCQ) hd0 (eLam18 hl))
        hS (Real.exp_pos _).le (div_nonneg (mul_nonneg hCQ hsub) hd0.le)).trans this
    cb_le := by show (989 / 1000 : ℝ) ≤ 1; norm_num }

include hv hd ht C in
theorem fair_of {t : ℚ} (g₁ : r.sc1 ≠ 0) (g₂ : r.sc2 = 4 * r.sc1) (t0 : 0 ≤ t) (t1 : 1250 * (r.sc1 ^ 4 * r.cap1) ≤ t ^ 2)
    (t2 : 4 * (49 * (r.sc1 ^ 2 * r.cap0) + 2 * t) ≤ b ^ 2 * 477308375200) (s : Pair) (hp : Passes r s) :
    MoulinTracked.Rejection.Fair Moulin.Proof.Lines.Kit.src (Chain.test r s) b := by
  have kb : 4 * (49 * ((r.sc1 : ℝ) ^ 2 * r.cap0) + 2 * √(1250 * ((r.sc1 : ℝ) ^ 4 * r.cap1))) ≤
      (b : ℝ) ^ 2 * Moulin.Proof.Lines.Kit.src.variance := by
    have a := Noise18.rle t1; have e := Noise18.rle t2; push_cast at a e
    have hs : √(1250 * ((r.sc1 : ℝ) ^ 4 * r.cap1)) ≤ t := by rwa [Real.sqrt_le_left (by exact_mod_cast t0)]
    rw [hv]; linarith
  have G (c : Chal) := lemG (gateNum hv hd ht C c s) (keyB r 4 g₁ g₂ hp c kb) (.inl 0) (shifted c s)
    ((PMF.mem_support_pure_iff _ _).2 rfl) trivial
  exact fair_of_gate r s (by exact_mod_cast C.b0) le_rfl le_rfl (.inl 0) G
theorem flat_at {D : ℕ} (g : r.sc1 ≤ r.sc2) (h : 2 * r.sc2 * 196 + 1 ≤ D) (h' : D ≤ 10 ^ 6) (s : Pair) (hs : InRange s) :
    MoulinTracked.Rejection.Flat (Chain.test r s) D := by
  refine flat_of r s hs g ?_
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  have a : (2 * r.sc2 * 196 + 1 : ℝ) ≤ D := by exact_mod_cast h
  have e : (D : ℝ) ≤ 10 ^ 6 := by exact_mod_cast h'
  rw [div_le_iff₀ pm_pos, show (Moulin.P : ℝ) = 16476570255361 from by norm_cast]
  linarith

theorem cert_first : Cert 1080660820728 11192940545858 (41594 / 1000000) (425 / 10 ^ 16) := by constructor <;> decide +kernel
theorem cert_second : Cert 1348691429588 10692616742653 (51993 / 1000000) (531 / 10 ^ 16) := by constructor <;> decide +kernel
theorem cert_third : Cert 1616696263796 10192341052131 (62391 / 1000000) (638 / 10 ^ 16) := by constructor <;> decide +kernel
end BlockSigner.Gate
