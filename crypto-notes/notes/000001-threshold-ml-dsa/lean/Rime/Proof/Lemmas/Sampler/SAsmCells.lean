import Rime.Proof.Lemmas.Sampler.SAsmDefs
import Rime.Proof.Lemmas.Sampler.SAsmTail
import Rime.Proof.Lemmas.Sampler.SHermBasic

open scoped BigOperators

namespace Rime.Lemmas.Sampler.S.Asm
open Rime.Lemmas.Sampler Rime.Lemmas.Sampler.S

theorem psi_neg_c (W x : ℝ) : ∀ n, psi W (-x) n = (-1) ^ n * psi W x n
  | 0 => by simp [psi]
  | 1 => by simp [psi]; ring
  | n + 2 => by
    rw [psi_succ_succ, psi_succ_succ, psi_neg_c W x (n + 1), psi_neg_c W x n]
    ring

theorem sR_neg_c (m : List ℕ) (W X : ℝ) : sR m W (-X) = sR m W X := by
  unfold sR
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [psi_neg_c, pow_mul]; norm_num

theorem FF_neg_c (num den : ℕ) (g : ℤ) : FF num den (-g) = FF num den g := by
  unfold FF Fr
  push_cast
  rw [mul_neg, sR_neg_c, gN_even]

theorem FF_natAbs (num den : ℕ) (g : ℤ) : FF num den g = FF num den (g.natAbs : ℤ) := by
  rcases Int.natAbs_eq g with h | h
  · rw [← h]
  · conv_lhs => rw [h]
    rw [FF_neg_c]

theorem TT_pos_c (m : List ℕ) : 0 < TT m := by unfold TT; positivity

theorem FF_eq (num den k : ℕ) :
    FF num den k = TT (ladder num den) * (EE num den k / √(2 * Real.pi * UU num den)) * sk num den k := by
  unfold FF Fr EE sk gN UU
  push_cast
  ring

theorem cc_FF (num den k : ℕ) (hU : 0 < UU num den) :
    cc num den * FF num den k = 2 ^ 256 * (EE num den k * sk num den k) := by
  rw [FF_eq]
  unfold cc
  have h1 : 0 < √(2 * Real.pi * UU num den) := Real.sqrt_pos.2 (by have := Real.pi_pos; positivity)
  have h2 := TT_pos_c (ladder num den)
  field_simp

theorem FF_gN (num den : ℕ) (g : ℤ) (hU : UU num den = TT (ladder num den) ^ 2 * vv num den) :
    FF num den g = gN (vv num den) g * sR (ladder num den) (4 * VV num den) (TT (ladder num den) * g) := by
  unfold FF Fr
  have h : 4 * VV num den - (Asum (ladder num den) 1 : ℝ) = TT (ladder num den) ^ 2 * vv num den := by
    rw [← hU]; rfl
  rw [h, gN_scale (TT_pos_c _)]
  have := (TT_pos_c (ladder num den)).ne'
  field_simp

theorem sqrt2piv_bounds {v : ℝ} (h1 : 123 ≤ v) (h2 : v ≤ 496) : 27.7 ≤ √(2 * Real.pi * v) ∧ √(2 * Real.pi * v) ≤ 55.83 := by
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  constructor
  · rw [Real.le_sqrt (by norm_num) (by positivity)]; nlinarith
  · rw [Real.sqrt_le_left (by norm_num)]; nlinarith

structure CellHyp (num den : ℕ) : Prop where
  den_pos : 0 < den
  par : Par (ladder num den) (4 * VV num den)
  fix : FixAt num den
  v1 : 124 ≤ V0 num den
  v2 : V0 num den ≤ 496
  v3 : V0 num den - 1 ≤ vv num den
  v4 : vv num den ≤ V0 num den
  U0 : 0 < UU num den
  Uv : UU num den = TT (ladder num den) ^ 2 * vv num den
  WV : 4 * VV num den = TT (ladder num den) ^ 2 * V0 num den
  k1c : k1N num den ≤ cutN num den
  c43 : cutN num den ≤ k1N num den + 43
  k1sq : ((k1N num den : ℕ) : ℝ) ^ 2 ≤ 100 * V0 num den
  cutT : ((cutN num den : ℝ) + 11) * TT (ladder num den) ≤ 13 * √(4 * VV num den)
  inc : ∀ k < 256, inCut num den (jj num den) k = true ↔ k ≤ cutN num den

variable {num den : ℕ}

theorem CellHyp.sR_near (h : CellHyp num den) (hS : SNear) {g : ℤ} (hg : |g| ≤ (cutN num den : ℤ)) :
    |sR (ladder num den) (4 * VV num den) (TT (ladder num den) * g) - 1| ≤ 1 / 50 := by
  apply hS _ _ _ h.par
  have hT := TT_pos_c (ladder num den)
  have hg' : |(g : ℝ)| ≤ (cutN num den : ℝ) := by exact_mod_cast hg
  rw [abs_mul, abs_of_pos hT]
  have := h.cutT
  nlinarith [abs_nonneg (g : ℝ)]

theorem CellHyp.gN_le (h : CellHyp num den) (x : ℝ) : gN (vv num den) x ≤ 1 / 27.7 := by
  have hb := (sqrt2piv_bounds (v := vv num den) (by linarith [h.v1, h.v3]) (by linarith [h.v2, h.v4])).1
  unfold gN
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  have : Real.exp (-x ^ 2 / (2 * vv num den)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have : 0 < vv num den := by linarith [h.v1, h.v3]
    have : 0 ≤ x ^ 2 / (2 * vv num den) := by positivity
    rw [neg_div]; linarith
  nlinarith

theorem CellHyp.FF_bounds (h : CellHyp num den) (hS : SNear) {g : ℤ} (hg : |g| ≤ (cutN num den : ℤ)) :
    0.98 * gN (vv num den) g ≤ FF num den g ∧ FF num den g ≤ 1.02 * gN (vv num den) g ∧ 0 < FF num den g ∧
      FF num den g ≤ 0.04 := by
  have hs := abs_le.1 (h.sR_near hS hg)
  have hv : 0 < vv num den := by linarith [h.v1, h.v3]
  have hg0 := gN_pos hv (g : ℝ)
  have hgl := h.gN_le (g : ℝ)
  rw [FF_gN num den g h.Uv]
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

theorem CellHyp.FF0_ge (h : CellHyp num den) (hS : SNear) : 0.0175 ≤ FF num den 0 := by
  have hb := (sqrt2piv_bounds (v := vv num den) (by linarith [h.v1, h.v3]) (by linarith [h.v2, h.v4])).2
  have h1 := (h.FF_bounds hS (g := 0) (by simp)).1
  have h2 : gN (vv num den) ((0 : ℤ) : ℝ) = 1 / √(2 * Real.pi * vv num den) := by
    unfold gN; simp
  rw [h2] at h1
  have h3 : 1 / 55.83 ≤ 1 / √(2 * Real.pi * vv num den) := by
    apply one_div_le_one_div_of_le (Real.sqrt_pos.2 (by have := Real.pi_pos; have : 0 < vv num den := (by linarith [h.v1, h.v3]); positivity)) hb
  linarith

theorem CellHyp.FF_core (h : CellHyp num den) (hS : SNear) {g : ℤ} (hg : |g| ≤ (k1N num den : ℤ)) :
    1.3524 / 2 ^ 79 ≤ FF num den g := by
  have hgc : |g| ≤ (cutN num den : ℤ) := hg.trans (by exact_mod_cast h.k1c)
  have h1 := (h.FF_bounds hS hgc).1
  have hk : ((g : ℝ)) ^ 2 ≤ 100 * V0 num den := by
    have hg' : |(g : ℝ)| ≤ (k1N num den : ℝ) := by exact_mod_cast hg
    have := h.k1sq
    have : (g : ℝ) ^ 2 ≤ ((k1N num den : ℕ) : ℝ) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hg' 2
    linarith
  have h2 := gN_min h.v1 h.v2 h.v3 h.v4 hk
  linarith

theorem CellHyp.EE_le (h : CellHyp num den) (hS : SNear) {k : ℕ} (hk : k ≤ cutN num den) :
    EE num den k ≤ 57 * FF num den k := by
  have hgc : |((k : ℤ))| ≤ (cutN num den : ℤ) := by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hk
  have hs := abs_le.1 (h.sR_near hS hgc)
  have hb := (sqrt2piv_bounds (v := vv num den) (by linarith [h.v1, h.v3]) (by linarith [h.v2, h.v4])).2
  have hT := TT_pos_c (ladder num den)
  have hsq : √(2 * Real.pi * UU num den) = TT (ladder num den) * √(2 * Real.pi * vv num den) := by
    rw [h.Uv, show 2 * Real.pi * (TT (ladder num den) ^ 2 * vv num den) =
      TT (ladder num den) ^ 2 * (2 * Real.pi * vv num den) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hT.le]
  have hE0 : 0 ≤ EE num den k := (Real.exp_pos _).le
  have e := FF_eq num den k
  rw [hsq] at e
  have hsk : 0.98 ≤ sk num den k := by unfold sk; push_cast at hs ⊢; linarith [hs.1]
  have hpos : 0 < √(2 * Real.pi * vv num den) := Real.sqrt_pos.2 (by have := Real.pi_pos; have : 0 < vv num den := (by linarith [h.v1, h.v3]); positivity)
  have e2 : FF num den k = EE num den k * sk num den k / √(2 * Real.pi * vv num den) := by
    rw [e]; field_simp
  rw [e2, mul_div_assoc', le_div_iff₀ hpos]
  have h1 : EE num den k * √(2 * Real.pi * vv num den) ≤ EE num den k * 55.83 := mul_le_mul_of_nonneg_left hb hE0
  have h2 : 57 * EE num den k * 0.98 ≤ 57 * EE num den k * sk num den k :=
    mul_le_mul_of_nonneg_left hsk (by positivity)
  nlinarith

theorem cutN_le (num den : ℕ) : cutN num den ≤ 255 := Nat.min_le_left _ _

theorem CellHyp.pp_fix (h : CellHyp num den) {k : ℕ} (hk : k < 256) :
    (k ≤ cutN num den → |errK num den k| ≤ 2 ^ 128 * EE num den k) ∧ (cutN num den < k → pp num den k = 0) := by
  have hF := h.fix
  unfold FixAt at hF
  simp only at hF
  obtain ⟨_, hall⟩ := hF
  obtain ⟨h1, h2⟩ := hall k hk
  have hinc := h.inc k hk
  unfold jj at hinc
  constructor
  · intro hkc
    have := h1 (hinc.2 hkc)
    unfold errK pp EE sk UU VV
    exact this
  · intro hkc
    have hf : inCut num den (ladder num den).length k = false := by
      cases hc : inCut num den (ladder num den).length k with
      | false => rfl
      | true => exact absurd (hinc.1 hc) (by omega)
    unfold pp
    rw [h2 hf]; simp

theorem CellHyp.sk_near (h : CellHyp num den) (hS : SNear) {k : ℕ} (hk : k ≤ cutN num den) :
    0.98 ≤ sk num den k ∧ sk num den k ≤ 1.02 := by
  have hgc : |((k : ℤ))| ≤ (cutN num den : ℤ) := by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hk
  have hs := abs_le.1 (h.sR_near hS hgc)
  unfold sk; push_cast at hs ⊢
  constructor <;> linarith [hs.1, hs.2]

theorem EE_zero (num den : ℕ) : EE num den 0 = 1 := by unfold EE; simp

theorem EE_nonneg (num den k : ℕ) : 0 ≤ EE num den k := (Real.exp_pos _).le

theorem CellHyp.pp_nonneg (h : CellHyp num den) (hS : SNear) {k : ℕ} (hk : k < 256) : 0 ≤ pp num den k := by
  rcases le_or_gt k (cutN num den) with hkc | hkc
  · have he := abs_le.1 ((h.pp_fix hk).1 hkc)
    have hs := (h.sk_near hS hkc).1
    have hE := EE_nonneg num den k
    have e : pp num den k = errK num den k + 2 ^ 256 * (if k = 0 then 1 else 2) * (EE num den k * sk num den k) := by
      unfold errK; ring
    rw [e]
    have hm : (1 : ℝ) ≤ (if k = 0 then 1 else 2) := by split_ifs <;> norm_num
    have h3 : 2 ^ 256 * (EE num den k * 0.98) ≤ 2 ^ 256 * (if k = 0 then 1 else 2) * (EE num den k * sk num den k) := by
      have : EE num den k * 0.98 ≤ EE num den k * sk num den k := mul_le_mul_of_nonneg_left hs hE
      have : EE num den k * 0.98 ≤ (if k = 0 then 1 else 2) * (EE num den k * sk num den k) := by nlinarith
      nlinarith
    nlinarith
  · rw [(h.pp_fix hk).2 hkc]

theorem CellHyp.pp0_ge (h : CellHyp num den) (hS : SNear) : 2 ^ 255 ≤ pp num den 0 := by
  have he := abs_le.1 ((h.pp_fix (k := 0) (by norm_num)).1 (Nat.zero_le _))
  have hs := (h.sk_near hS (Nat.zero_le _)).1
  rw [EE_zero] at he
  have e : pp num den 0 = errK num den 0 + 2 ^ 256 * (EE num den 0 * sk num den 0) := by unfold errK; simp
  rw [e, EE_zero]
  nlinarith

theorem CellHyp.SS_ge (h : CellHyp num den) (hS : SNear) : pp num den 0 ≤ SS num den := by
  have hlen := h.fix.1
  obtain ⟨p0, rest, hp⟩ : ∃ p0 rest, pList num den (ladder num den) = p0 :: rest := by
    cases hc : pList num den (ladder num den) with
    | nil => rw [hc] at hlen; simp at hlen
    | cons a r => exact ⟨a, r, rfl⟩
  have hrl : rest.length = 255 := by rw [hp] at hlen; simpa using hlen
  have hnn : ∀ x ∈ rest, (0 : ℤ) ≤ x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
    have := h.pp_nonneg hS (k := i + 1) (by omega)
    unfold pp at this
    rw [hp, List.getD_cons_succ, List.getD_eq_getElem _ _ hi] at this
    exact_mod_cast this
  unfold SS pp
  rw [hp, List.sum_cons, List.getD_cons_zero, Int.cast_add]
  have : (0 : ℤ) ≤ rest.sum := List.sum_nonneg hnn
  have : (0 : ℝ) ≤ ((rest.sum : ℤ) : ℝ) := by exact_mod_cast this
  linarith

theorem CellHyp.SS_big (h : CellHyp num den) (hS : SNear) : 2 ^ 255 ≤ SS num den :=
  (h.pp0_ge hS).trans (h.SS_ge hS)

theorem CellHyp.err_rel (h : CellHyp num den) (hS : SNear) {k : ℕ} (hk : k ≤ cutN num den) :
    |errK num den k| / SS num den ≤ FF num den k / 2 ^ 121 := by
  have hk256 : k < 256 := by have := cutN_le num den; omega
  have he := (h.pp_fix hk256).1 hk
  have hE := h.EE_le hS hk
  have hSS := h.SS_big hS
  have hSp : (0 : ℝ) < SS num den := by linarith [show (0 : ℝ) < 2 ^ 255 by positivity]
  rw [div_le_iff₀ hSp]
  have hF0 : 0 ≤ FF num den k := by
    have := (h.FF_bounds hS (g := (k : ℤ)) (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hk)).2.2.1
    exact this.le
  calc |errK num den k| ≤ 2 ^ 128 * EE num den k := he
    _ ≤ 2 ^ 128 * (57 * FF num den k) := by gcongr
    _ ≤ FF num den k / 2 ^ 121 * 2 ^ 255 := by
        have : (2 : ℝ) ^ 128 * 57 ≤ 2 ^ 255 / 2 ^ 121 := by norm_num
        nlinarith
    _ ≤ FF num den k / 2 ^ 121 * SS num den := by gcongr

theorem CellHyp.pp_split (h : CellHyp num den) (k : ℕ) :
    pp num den k / SS num den = (if k = 0 then 1 else 2) * lamA num den * FF num den k + errK num den k / SS num den := by
  have hc := cc_FF num den k h.U0
  unfold lamA
  have e : pp num den k = errK num den k + (if k = 0 then 1 else 2) * (cc num den * FF num den k) := by
    rw [hc]; unfold errK; ring
  rw [e]; ring

theorem CellHyp.SS_pos (h : CellHyp num den) (hS : SNear) : 0 < SS num den := by
  have := h.SS_big hS; have : (0 : ℝ) < 2 ^ 255 := by positivity
  linarith

theorem CellHyp.nu_bounds (h : CellHyp num den) (hS : SNear) :
    (∀ k : ℕ, 1 ≤ k → k < 256 →
      2 * lamA num den * FF num den (k : ℤ) + errK num den k / SS num den - 1 / 2 ^ 104 < nu num den k ∧
        nu num den k ≤ 2 * lamA num den * FF num den (k : ℤ) + errK num den k / SS num den) ∧
    lamA num den * FF num den 0 + errK num den 0 / SS num den ≤ nu num den 0 ∧
      nu num den 0 ≤ lamA num den * FF num den 0 + errK num den 0 / SS num den + 255 / 2 ^ 104 := by
  have hw := weights_cells num den (h.SS_pos hS) h.fix.1
  have e : ∀ k, pp num den k / SS num den =
      (if k = 0 then 1 else 2) * lamA num den * FF num den k + errK num den k / SS num den := h.pp_split
  refine ⟨fun k hk1 hk2 => ?_, ?_, ?_⟩
  · have := hw.1 k hk1 hk2
    have ek := e k
    rw [if_neg (by omega)] at ek
    change pp num den k / SS num den - 1 / 2 ^ 104 < nu num den k ∧ nu num den k ≤ pp num den k / SS num den at this
    rw [ek] at this; exact this
  · have := hw.2.1
    change pp num den 0 / SS num den ≤ nu num den 0 at this
    rw [e 0, if_pos rfl, one_mul] at this; exact this
  · have := hw.2.2
    change nu num den 0 ≤ pp num den 0 / SS num den + 255 / 2 ^ 104 at this
    rw [e 0, if_pos rfl, one_mul] at this; exact this

theorem CellHyp.cell (h : CellHyp num den) (hS : SNear) {g : ℤ} (hg : |g| ≤ (cutN num den : ℤ)) :
    0 < FF num den g ∧ 0 ≤ rA num den g ∧
    wc num den g ≤ lamA num den * FF num den g + FF num den g / 2 ^ 84 ∧
    |eA num den g| ≤ FF num den g / 2 ^ 26 ∧
    eA num den g ^ 2 / FF num den g ≤ (if g.natAbs ≤ k1N num den then 0.74 / 2 ^ 131 else 1 / 2 ^ 248) ∧
    |eA num den g| ≤ 1.01 / 2 ^ 105 + (if g = 0 then 256 / 2 ^ 104 else 0) ∧
    rA num den g ≤ (if g.natAbs ≤ k1N num den then 0 else 1 / 2 ^ 105) := by
  set k := g.natAbs with hkdef
  have hkz : (k : ℤ) = |g| := Int.natCast_natAbs g
  have hk : k ≤ cutN num den := by have : (k : ℤ) ≤ cutN num den := by rw [hkz]; exact hg
                                   exact_mod_cast this
  have hk256 : k < 256 := by have := cutN_le num den; omega
  have hFg : FF num den g = FF num den k := FF_natAbs num den g
  have hFb := h.FF_bounds hS (g := (k : ℤ)) (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hk)
  have hF0 : 0 < FF num den k := hFb.2.2.1
  have hF4 : FF num den k ≤ 0.04 := hFb.2.2.2
  have her := h.err_rel hS hk
  have hSp := h.SS_pos hS
  have herr : |errK num den k / SS num den| ≤ FF num den k / 2 ^ 121 := by
    rw [abs_div, abs_of_pos hSp]; exact her
  have herr' := abs_le.1 herr
  obtain ⟨hnu, hnu0a, hnu0b⟩ := h.nu_bounds hS
  rw [hFg]
  by_cases hg0 : g = 0
  ·
    have hk0 : k = 0 := by rw [hkdef, hg0]; rfl
    have hF00 := h.FF0_ge hS
    rw [hk0] at hF0 hF4 herr' ⊢
    have hwc : wc num den g = nu num den 0 := by unfold wc; rw [if_pos hg0]
    have heA : eA num den g = nu num den 0 - lamA num den * FF num den 0 := by
      unfold eA; rw [if_pos (by first | simp [hg0] | simp [hk0] | exact Nat.zero_le _), hwc, hFg, hk0]; rfl
    have hrA : rA num den g = 0 := by
      unfold rA; rw [if_pos (by first | simp [hg0] | simp [hk0] | exact Nat.zero_le _)]
    have he1 : |eA num den g| ≤ FF num den 0 / 2 ^ 121 + 255 / 2 ^ 104 := by
      rw [heA, abs_le]; constructor <;> linarith
    have he2 : |eA num den g| ≤ 256 / 2 ^ 104 := by
      have : FF num den 0 / 2 ^ 121 ≤ 1 / 2 ^ 104 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith
    refine ⟨hF0, by rw [hrA], ?_, ?_, ?_, ?_, ?_⟩
    · rw [hwc]
      have : FF num den 0 / 2 ^ 121 + 255 / 2 ^ 104 ≤ FF num den 0 / 2 ^ 84 := by
        have : (0.0175 : ℝ) * (1 / 2 ^ 84 - 1 / 2 ^ 121) ≥ 255 / 2 ^ 104 := by norm_num
        have h2 : FF num den 0 * (1 / 2 ^ 84 - 1 / 2 ^ 121) ≥ 0.0175 * (1 / 2 ^ 84 - 1 / 2 ^ 121) :=
          mul_le_mul_of_nonneg_right hF00 (by norm_num)
        have e : FF num den 0 / 2 ^ 84 - FF num den 0 / 2 ^ 121 = FF num den 0 * (1 / 2 ^ 84 - 1 / 2 ^ 121) := by ring
        linarith
      linarith
    · have : 256 / 2 ^ 104 ≤ FF num den 0 / 2 ^ 26 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      linarith
    · rw [if_pos (by first | simp [hg0] | simp [hk0] | exact Nat.zero_le _)]
      rw [div_le_iff₀ hF0]
      have hsq : eA num den g ^ 2 ≤ (256 / 2 ^ 104) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) he2 2
      have : (256 / 2 ^ 104 : ℝ) ^ 2 ≤ 0.74 / 2 ^ 131 * 0.0175 := by norm_num
      nlinarith
    · rw [if_pos hg0]; linarith [show (0 : ℝ) ≤ 1.01 / 2 ^ 105 by positivity]
    · rw [hrA]; split_ifs <;> norm_num
  ·
    have hk1 : 1 ≤ k := by rw [hkdef]; exact Int.natAbs_pos.2 hg0
    have hwc : wc num den g = nu num den k / 2 := by unfold wc; rw [if_neg hg0]
    obtain ⟨hlo, hhi⟩ := hnu k hk1 hk256
    have hw1 : lamA num den * FF num den k + errK num den k / SS num den / 2 - 1 / 2 ^ 105 < wc num den g := by
      rw [hwc]; linarith
    have hw2 : wc num den g ≤ lamA num den * FF num den k + errK num den k / SS num den / 2 := by
      rw [hwc]; linarith
    have hupF : FF num den k / 2 ^ 122 ≤ FF num den k / 2 ^ 84 := by
      apply div_le_div_of_nonneg_left hF0.le (by positivity); norm_num
    by_cases hkk : k ≤ k1N num den
    · have heA : eA num den g = wc num den g - lamA num den * FF num den k := by
        unfold eA; rw [if_pos (by exact hkk), hFg]
      have hrA : rA num den g = 0 := by unfold rA; rw [if_pos (by exact hkk)]
      have hcore := h.FF_core hS (g := (k : ℤ)) (by rw [abs_of_nonneg (by positivity)]; exact_mod_cast hkk)
      have he1 : |eA num den g| ≤ FF num den k / 2 ^ 122 + 1 / 2 ^ 105 := by
        rw [heA, abs_le]; constructor <;> linarith
      have he3 : |eA num den g| ≤ 1.01 / 2 ^ 105 := by
        have : FF num den k / 2 ^ 122 ≤ 0.01 / 2 ^ 105 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        linarith
      refine ⟨hF0, by rw [hrA], by linarith, ?_, ?_, ?_, ?_⟩
      · have : FF num den k / 2 ^ 122 + 1 / 2 ^ 105 ≤ FF num den k / 2 ^ 26 := by
          have : (1 : ℝ) / 2 ^ 105 ≤ (1.3524 / 2 ^ 79) * (1 / 2 ^ 26 - 1 / 2 ^ 122) := by norm_num
          have h2 : (1.3524 / 2 ^ 79) * (1 / 2 ^ 26 - 1 / 2 ^ 122) ≤ FF num den k * (1 / 2 ^ 26 - 1 / 2 ^ 122) :=
            mul_le_mul_of_nonneg_right hcore (by norm_num)
          have e : FF num den k / 2 ^ 26 - FF num den k / 2 ^ 122 = FF num den k * (1 / 2 ^ 26 - 1 / 2 ^ 122) := by ring
          linarith
        linarith
      · rw [if_pos (by exact hkk), div_le_iff₀ hF0]
        have hsq : eA num den g ^ 2 ≤ (1.01 / 2 ^ 105) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) he3 2
        have hsq' : eA num den g ^ 2 ≤ (1 / 2 ^ 105 + 0.04 / 2 ^ 122) ^ 2 := by
          have : |eA num den g| ≤ 1 / 2 ^ 105 + 0.04 / 2 ^ 122 := by
            have : FF num den k / 2 ^ 122 ≤ 0.04 / 2 ^ 122 := by gcongr
            linarith
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
        have : (1 / 2 ^ 105 + 0.04 / 2 ^ 122 : ℝ) ^ 2 ≤ 0.74 / 2 ^ 131 * (1.3524 / 2 ^ 79) := by norm_num
        have h3 : 0.74 / 2 ^ 131 * (1.3524 / 2 ^ 79) ≤ 0.74 / 2 ^ 131 * FF num den k :=
          mul_le_mul_of_nonneg_left hcore (by positivity)
        linarith
      · rw [if_neg hg0]; linarith
      · rw [hrA]; split_ifs <;> norm_num
    · have heA : eA num den g = errK num den k / (2 * SS num den) := by
        unfold eA; rw [if_neg (by exact hkk)]
      have hrA : rA num den g = lamA num den * FF num den k + errK num den k / (2 * SS num den) - wc num den g := by
        unfold rA; rw [if_neg (by exact hkk), hFg]
      have e2 : errK num den k / (2 * SS num den) = errK num den k / SS num den / 2 := by ring
      have he1 : |eA num den g| ≤ FF num den k / 2 ^ 122 := by
        rw [heA, e2, abs_div, abs_two]
        have := herr; linarith [show FF num den k / 2 ^ 121 / 2 = FF num den k / 2 ^ 122 by ring]
      refine ⟨hF0, by rw [hrA, e2]; linarith, by linarith, ?_, ?_, ?_, ?_⟩
      · have : FF num den k / 2 ^ 122 ≤ FF num den k / 2 ^ 26 := by
          apply div_le_div_of_nonneg_left hF0.le (by positivity); norm_num
        linarith
      · rw [if_neg (by exact hkk), div_le_iff₀ hF0]
        have hsq : eA num den g ^ 2 ≤ (FF num den k / 2 ^ 122) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) he1 2
        have : (FF num den k / 2 ^ 122) ^ 2 ≤ 1 / 2 ^ 248 * FF num den k := by
          rw [div_pow]
          have : FF num den k ^ 2 ≤ 0.04 * FF num den k := by nlinarith
          have : FF num den k ^ 2 / (2 ^ 122) ^ 2 ≤ 0.04 * FF num den k / (2 ^ 122) ^ 2 := by gcongr
          have e3 : 0.04 * FF num den k / ((2 : ℝ) ^ 122) ^ 2 ≤ 1 / 2 ^ 248 * FF num den k := by
            rw [show ((2 : ℝ) ^ 122) ^ 2 = 2 ^ 244 by norm_num]
            have : (0.04 : ℝ) / 2 ^ 244 ≤ 1 / 2 ^ 248 := by norm_num
            have e4 : 0.04 * FF num den k / (2 : ℝ) ^ 244 = 0.04 / 2 ^ 244 * FF num den k := by ring
            rw [e4]; exact mul_le_mul_of_nonneg_right this hF0.le
          linarith
        linarith
      · rw [if_neg hg0]
        have : FF num den k / 2 ^ 122 ≤ 0.01 / 2 ^ 105 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        linarith
      · rw [if_neg (by exact hkk), hrA, e2]; linarith

theorem filter_core (c k : ℕ) (hk : k ≤ c) :
    (Finset.Icc (-(c : ℤ)) c).filter (fun g : ℤ => g.natAbs ≤ k) = Finset.Icc (-(k : ℤ)) k := by
  ext g
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨_, h⟩; omega
  · rintro ⟨h1, h2⟩; omega

theorem card_Icc_sym (c : ℕ) : (Finset.Icc (-(c : ℤ)) c).card = 2 * c + 1 := by
  rw [Int.card_Icc]; omega

theorem card_core_tail (c k : ℕ) (hk : k ≤ c) :
    ((Finset.Icc (-(c : ℤ)) c).filter (fun g : ℤ => g.natAbs ≤ k)).card = 2 * k + 1 ∧
      ((Finset.Icc (-(c : ℤ)) c).filter (fun g : ℤ => ¬ g.natAbs ≤ k)).card = 2 * (c - k) := by
  have h1 := Finset.card_filter_add_card_filter_not (s := Finset.Icc (-(c : ℤ)) c)
    (fun g : ℤ => g.natAbs ≤ k)
  rw [filter_core c k hk, card_Icc_sym, card_Icc_sym] at h1
  rw [filter_core c k hk, card_Icc_sym]
  omega

theorem sum_two (c k : ℕ) (hk : k ≤ c) (a b : ℝ) :
    ∑ g ∈ Finset.Icc (-(c : ℤ)) c, (if g.natAbs ≤ k then a else b) = (2 * k + 1 : ℕ) * a + (2 * (c - k) : ℕ) * b := by
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    (card_core_tail c k hk).1, (card_core_tail c k hk).2]

theorem cells_bounds (num den : ℕ) (hden : 0 < den) (hP : Par (ladder num den) (4 * VV num den))
    (hFix : FixAt num den) (_hW : WeightsOK (weights num den)) (hS : SNear)
    (h1 : 124 ≤ V0 num den ∧ V0 num den ≤ 496 ∧ V0 num den - 1 ≤ vv num den ∧ vv num den ≤ V0 num den)
    (h2 : 0 < UU num den ∧ UU num den = TT (ladder num den) ^ 2 * vv num den ∧
      4 * VV num den = TT (ladder num den) ^ 2 * V0 num den)
    (h3 : k1N num den ≤ cutN num den ∧ cutN num den ≤ k1N num den + 43 ∧
      ((k1N num den : ℕ) : ℝ) ^ 2 ≤ 100 * V0 num den)
    (h4 : ((cutN num den : ℝ) + 11) * TT (ladder num den) ≤ 13 * √(4 * VV num den))
    (h5 : ∀ k < 256, inCut num den (jj num den) k = true ↔ k ≤ cutN num den) :
    (∀ g ∈ Finset.Icc (-(cutN num den : ℤ)) (cutN num den), 0 < FF num den g) ∧
    (∀ g ∈ Finset.Icc (-(cutN num den : ℤ)) (cutN num den), 0 ≤ rA num den g) ∧
    (∀ g ∈ Finset.Icc (-(cutN num den : ℤ)) (cutN num den),
      wc num den g ≤ lamA num den * FF num den g + FF num den g / 2 ^ 84) ∧
    (∀ g ∈ Finset.Icc (-(cutN num den : ℤ)) (cutN num den), |eA num den g| ≤ FF num den g / 2 ^ 26) ∧
    ∑ g ∈ Finset.Icc (-(cutN num den : ℤ)) (cutN num den), eA num den g ^ 2 / FF num den g ≤ 1 / 2 ^ 122 ∧
    ∑ g ∈ Finset.Icc (-(cutN num den : ℤ)) (cutN num den), |eA num den g| ≤ 1 / 2 ^ 90 ∧
    ∑ g ∈ Finset.Icc (-(cutN num den : ℤ)) (cutN num den), rA num den g ≤ 43 / 2 ^ 104 := by
  have h : CellHyp num den := ⟨hden, hP, hFix, h1.1, h1.2.1, h1.2.2.1, h1.2.2.2, h2.1, h2.2.1, h2.2.2,
    h3.1, h3.2.1, h3.2.2, h4, h5⟩
  have hcell : ∀ g ∈ Finset.Icc (-(cutN num den : ℤ)) (cutN num den), _ := fun g hg =>
    h.cell hS (g := g) (abs_le.2 ⟨(Finset.mem_Icc.1 hg).1, (Finset.mem_Icc.1 hg).2⟩)
  have hk1 : k1N num den ≤ 222 := by
    by_contra hc
    have : (223 : ℝ) ≤ (k1N num den : ℝ) := by exact_mod_cast (not_le.mp hc)
    have : (223 : ℝ) ^ 2 ≤ ((k1N num den : ℕ) : ℝ) ^ 2 := pow_le_pow_left₀ (by norm_num) this 2
    linarith [h.k1sq, h.v2]
  have hcut : cutN num den ≤ 255 := cutN_le num den
  have hk1c := h.k1c
  have hc43 := h.c43
  refine ⟨fun g hg => (hcell g hg).1, fun g hg => (hcell g hg).2.1, fun g hg => (hcell g hg).2.2.1,
    fun g hg => (hcell g hg).2.2.2.1, ?_, ?_, ?_⟩
  · calc ∑ g ∈ Finset.Icc (-(cutN num den : ℤ)) (cutN num den), eA num den g ^ 2 / FF num den g
        ≤ ∑ g ∈ Finset.Icc (-(cutN num den : ℤ)) (cutN num den),
            (if g.natAbs ≤ k1N num den then 0.74 / 2 ^ 131 else 1 / 2 ^ 248) :=
          Finset.sum_le_sum fun g hg => (hcell g hg).2.2.2.2.1
      _ = ((2 * k1N num den + 1 : ℕ) : ℝ) * (0.74 / 2 ^ 131) + ((2 * (cutN num den - k1N num den) : ℕ) : ℝ) * (1 / 2 ^ 248) :=
          sum_two _ _ hk1c _ _
      _ ≤ 445 * (0.74 / 2 ^ 131) + 511 * (1 / 2 ^ 248) := by
          gcongr
          · have : 2 * k1N num den + 1 ≤ 445 := by omega
            exact_mod_cast this
          · have : 2 * (cutN num den - k1N num den) ≤ 511 := by omega
            exact_mod_cast this
      _ ≤ 1 / 2 ^ 122 := by norm_num
  · calc ∑ g ∈ Finset.Icc (-(cutN num den : ℤ)) (cutN num den), |eA num den g|
        ≤ ∑ g ∈ Finset.Icc (-(cutN num den : ℤ)) (cutN num den),
            (1.01 / 2 ^ 105 + (if g = 0 then 256 / 2 ^ 104 else 0)) :=
          Finset.sum_le_sum fun g hg => (hcell g hg).2.2.2.2.2.1
      _ = ((2 * cutN num den + 1 : ℕ) : ℝ) * (1.01 / 2 ^ 105) + 256 / 2 ^ 104 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, card_Icc_sym, Finset.sum_ite_eq']
          rw [if_pos (by simp)]
      _ ≤ 511 * (1.01 / 2 ^ 105) + 256 / 2 ^ 104 := by
          gcongr
          have : 2 * cutN num den + 1 ≤ 511 := by omega
          exact_mod_cast this
      _ ≤ 1 / 2 ^ 90 := by norm_num
  · calc ∑ g ∈ Finset.Icc (-(cutN num den : ℤ)) (cutN num den), rA num den g
        ≤ ∑ g ∈ Finset.Icc (-(cutN num den : ℤ)) (cutN num den),
            (if g.natAbs ≤ k1N num den then (0 : ℝ) else 1 / 2 ^ 105) :=
          Finset.sum_le_sum fun g hg => (hcell g hg).2.2.2.2.2.2
      _ = ((2 * k1N num den + 1 : ℕ) : ℝ) * 0 + ((2 * (cutN num den - k1N num den) : ℕ) : ℝ) * (1 / 2 ^ 105) :=
          sum_two _ _ hk1c _ _
      _ ≤ 0 + 86 * (1 / 2 ^ 105) := by
          rw [mul_zero]
          gcongr
          have : 2 * (cutN num den - k1N num den) ≤ 86 := by omega
          exact_mod_cast this
      _ = 43 / 2 ^ 104 := by norm_num

end Rime.Lemmas.Sampler.S.Asm
