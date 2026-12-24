import Rime.Proof.Lemmas.Sampler.Analysis8
import Rime.Proof.Lemmas.Sampler.Analysis9

open scoped BigOperators

set_option exponentiation.threshold 400

namespace Rime.Lemmas.Sampler.Analysis
open Rime.Lemmas.Sampler.Close

variable {num den : ℕ}

noncomputable def Wn (num den : ℕ) : Finset ℤ := Finset.Icc (-(Gc num den : ℤ)) (Gc num den)

theorem J0.far_count (h : J0 num den) :
    ∑ y ∈ Wn num den, (if 88 * Vr num den < (y : ℝ) ^ 2 then (1 : ℝ) else 0) ≤ 118 := by
  have hV := h.V_pos
  have hV496 := h.V_le
  unfold Wn
  rw [sum_Icc_even (fun y : ℤ => if 88 * Vr num den < (y : ℝ) ^ 2 then (1 : ℝ) else 0)
    (fun y => by push_cast; rw [neg_sq])]
  rw [if_neg (by push_cast; nlinarith)]
  obtain ⟨b1, b2⟩ := h.sqrt_facts 88
  push_cast at b1 b2
  set b := Nat.sqrt (88 * num / den) with hb
  have hsub : ∑ g ∈ Finset.Icc 1 (Gc num den), (if 88 * Vr num den < ((g : ℤ) : ℝ) ^ 2 then (1 : ℝ) else 0) ≤
      ∑ g ∈ Finset.Icc (b + 1) (Gc num den), (1 : ℝ) := by
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro g hg
      simp only [Finset.mem_filter, Finset.mem_Icc] at hg ⊢
      refine ⟨?_, hg.1.2⟩
      by_contra hc; push Not at hc
      have : (g : ℝ) ≤ b := by exact_mod_cast (by omega : g ≤ b)
      have : (0 : ℝ) ≤ g := g.cast_nonneg
      push_cast at hg b1
      nlinarith [hg.2]
    · intro _ _ _; norm_num
  have hcount : ∑ g ∈ Finset.Icc (b + 1) (Gc num den), (1 : ℝ) ≤ 59 := by
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
    have ha := h.le_G_of_le_Gc (le_refl (Gc num den))
    have key : Gc num den ≤ b + 59 := by
      by_contra hc; push Not at hc
      have hc' : (b : ℝ) + 60 ≤ Gc num den := by exact_mod_cast hc
      have hb0 : (0 : ℝ) ≤ b := b.cast_nonneg
      set G : ℝ := (Gc num den : ℝ)
      have hA : G ^ 2 ≤ 144 * 496 := by nlinarith
      have hG268 : G ≤ 268 := by nlinarith
      have hG60 : 60 ≤ G := by linarith
      have hbb : ((b : ℝ) + 1) ^ 2 ≤ (G - 59) ^ 2 := by
        apply pow_le_pow_left₀ (by linarith) (by linarith)
      have hprod : 0 ≤ (G - 60) * (268 - G) := mul_nonneg (by linarith) (by linarith)
      nlinarith
    have : Gc num den + 1 - (b + 1) ≤ 59 := by omega
    exact_mod_cast this
  linarith

theorem J0.Scut_le (h : J0 num den) : Scut num den ≤ 511 := by
  unfold Scut
  calc ∑ y ∈ Finset.Icc (-(Gc num den : ℤ)) (Gc num den), gau (Vr num den) y
      ≤ ∑ y ∈ Finset.Icc (-(Gc num den : ℤ)) (Gc num den), (1 : ℝ) := Finset.sum_le_sum fun y _ => by
        unfold gau; exact Real.exp_le_one_iff.2 (by
          have : 0 ≤ ((y : ℝ)) ^ 2 / (2 * Vr num den) := by have := h.V_pos; positivity
          rw [neg_div]; linarith)
    _ = 2 * Gc num den + 1 := by
        rw [Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one]
        have : ((Gc num den : ℤ) + 1 - -(Gc num den : ℤ)).toNat = 2 * Gc num den + 1 := by omega
        rw [this]; push_cast; ring
    _ ≤ 511 := by have : (Gc num den : ℝ) ≤ 255 := by exact_mod_cast (@Gc_le num den)
                  linarith

theorem exp_neg44 : 1 / 2 ^ 64 ≤ Real.exp (-44) := by
  have h1 := Real.log_two_gt_d9
  have h2 : Real.exp (((64 : ℕ) : ℝ) * Real.log 2) = 2 ^ 64 := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [Real.exp_neg, one_div]
  apply inv_anti₀ (Real.exp_pos _)
  rw [← h2]; apply Real.exp_le_exp.2; push_cast; linarith

theorem DV_eq (y : ℤ) : DV num den y = gau (Vr num den) y / ∑' z : ℤ, gau (Vr num den) z := rfl

theorem gau_le_one {V : ℝ} (hV : 0 < V) (y : ℝ) : gau V y ≤ 1 := by
  unfold gau; exact Real.exp_le_one_iff.2 (by
    have : 0 ≤ y ^ 2 / (2 * V) := by positivity
    rw [neg_div]; linarith)

theorem gau_zero (V : ℝ) : gau V 0 = 1 := by unfold gau; simp

theorem PV_nonneg' (B : Blk) (y : ℤ) : 0 ≤ PV B y := by unfold PV; positivity

theorem J0.point (h : J0 num den) {T : ℝ} (hT0 : 0 ≤ T) (hTle : T ≤ Scut num den / 2 ^ 97)
    (hZ : ∑' z : ℤ, gau (Vr num den) z = Scut num den + T) {y : ℤ} (hy : y ∈ Wn num den) :
    PV (blk num den) y ≤ DV num den y * (1 + 1 / 2 ^ 86) ∧
      DV num den y - PV (blk num den) y ≤ 1 / 2 ^ 105 + 1 / 2 ^ 125 := by
  have hV := h.V_pos
  have hSc1 := @Scut_ge_one num den
  have hSc511 := h.Scut_le
  have hSc0 : 0 < Scut num den := by linarith
  set Sc := Scut num den with hScdef
  set Z := ∑' z : ℤ, gau (Vr num den) z with hZdef
  have hZSc : Sc ≤ Z := by rw [hZ]; linarith
  have hZ0 : 0 < Z := by linarith
  have hZ512 : Z ≤ 512 := by
    rw [hZ]
    have : T ≤ 511 / 2 ^ 97 := hTle.trans (by gcongr)
    have : (511 : ℝ) / 2 ^ 97 ≤ 1 := by norm_num
    linarith
  have hZSc2 : Z / Sc ≤ 1 + 1 / 2 ^ 97 := by
    rw [div_le_iff₀ hSc0, hZ]
    have : T ≤ Sc * (1 / 2 ^ 97) := by rw [mul_one_div]; exact hTle
    linarith
  have hZSc1 : 1 ≤ Z / Sc := by rw [le_div_iff₀ hSc0]; linarith
  have hS := h.S_close
  rw [← hScdef] at hS
  have hDV : DV num den y = gau (Vr num den) y / Z := DV_eq y
  have hPV := h.PV_eq y
  unfold Wn at hy
  rw [Finset.mem_Icc] at hy
  have hDle1 : DV num den y ≤ 1 := by
    rw [hDV, div_le_one hZ0]; exact (gau_le_one hV _).trans (by linarith)
  have hD0 : 0 < DV num den y := by rw [hDV]; exact div_pos (gau_pos _ _) hZ0
  by_cases hy0 : y = 0
  ·
    subst hy0
    rw [if_pos rfl] at hPV
    obtain ⟨p1, p2⟩ := h.P0_bounds
    have hPV' : PV (blk num den) 0 = (nJ num den 0 : ℝ) / 2 ^ 104 := by
      rw [hPV]; push_cast
      first
      | (field_simp; ring)
      | field_simp
    have hE0 : (EJ num den 0 : ℝ) = 2 ^ 256 := by unfold EJ ea one; push_cast; ring
    have hr := ratio_bounds (E := EJ num den 0) (S := SJ num den) (e := 1) (Sc := Sc) one_pos hSc0
      (by rw [hE0]; simp) hS
    have hDV0 : DV num den 0 = 1 / Z := by rw [hDV]; push_cast; rw [gau_zero]
    rw [hPV', hDV0]
    have hD1 : 1 / Sc = 1 / Z * (Z / Sc) := by field_simp
    constructor
    · calc (nJ num den 0 : ℝ) / 2 ^ 104 ≤ (EJ num den 0 : ℝ) / SJ num den + 255 / 2 ^ 104 := p2
        _ ≤ 1 / Sc * (1 + 1 / 2 ^ 125) + 255 / 2 ^ 104 := by linarith [hr.1]
        _ ≤ 1 / Z * ((1 + 1 / 2 ^ 97) * (1 + 1 / 2 ^ 125)) + 1 / Z * (512 * 255 / 2 ^ 104) := by
            rw [hD1]
            have h1 : 1 / Z * (Z / Sc) * (1 + 1 / 2 ^ 125) ≤ 1 / Z * ((1 + 1 / 2 ^ 97) * (1 + 1 / 2 ^ 125)) := by
              rw [mul_assoc]; gcongr
            have h2 : (255 : ℝ) / 2 ^ 104 ≤ 1 / Z * (512 * 255 / 2 ^ 104) := by
              rw [show 1 / Z * (512 * 255 / 2 ^ 104) = (512 * 255 / Z) / 2 ^ 104 by field_simp]
              apply div_le_div_of_nonneg_right _ (by positivity)
              rw [le_div_iff₀ hZ0]; nlinarith
            linarith
        _ ≤ 1 / Z * (1 + 1 / 2 ^ 86) := by
            rw [← mul_add]; apply mul_le_mul_of_nonneg_left _ (by positivity); norm_num
    · have : 1 / Sc * (1 - 1 / 2 ^ 125) ≤ (nJ num den 0 : ℝ) / 2 ^ 104 := hr.2.trans p1
      have h3 : 1 / Z * (1 - 1 / 2 ^ 125) ≤ 1 / Sc * (1 - 1 / 2 ^ 125) := by
        apply mul_le_mul_of_nonneg_right _ (by norm_num)
        exact one_div_le_one_div_of_le hSc0 hZSc
      have h4 : 1 / Z ≤ 1 := by rw [div_le_one hZ0]; linarith
      nlinarith
  ·
    set g := y.natAbs with hg
    have hg1 : 1 ≤ g := by omega
    have hgG : g ≤ Gc num den := by omega
    have hg256 : g < 256 := by have := @Gc_le num den; omega
    rw [if_neg hy0, if_pos hg256] at hPV
    have hPV' : PV (blk num den) y = (fJ num den g : ℝ) / 2 ^ 105 := by
      rw [hPV, h.nJ_pos_eq hg1 hg256]
    obtain ⟨f1, f2⟩ := h.fJ_bounds hg1 hgG
    have hgy : gau (Vr num den) (g : ℝ) = gau (Vr num den) (y : ℝ) := by
      unfold gau; congr 2; rw [hg, Nat.cast_natAbs, Int.cast_abs, sq_abs]
    have hr := ratio_bounds (E := EJ num den g) (S := SJ num den) (e := gau (Vr num den) g) (Sc := Sc)
      (gau_pos _ _) hSc0 (h.e_close (h.le_G_of_le_Gc hgG)) hS
    rw [hgy] at hr
    have hS0 : (0 : ℝ) < SJ num den := by exact_mod_cast h.S_pos
    have eP : (fJ num den g : ℝ) / 2 ^ 105 ≤ (EJ num den g : ℝ) / SJ num den := by
      rw [div_le_div_iff₀ (by positivity) hS0]
      have := f2; rw [le_div_iff₀ hS0] at this; nlinarith
    have eP2 : (EJ num den g : ℝ) / SJ num den - 1 / 2 ^ 105 < (fJ num den g : ℝ) / 2 ^ 105 := by
      have := f1
      have e3 : 2 * (EJ num den g : ℝ) * 2 ^ 104 / SJ num den = (EJ num den g : ℝ) / SJ num den * 2 ^ 105 := by
        rw [pow_succ]
        first
        | (field_simp; ring)
        | field_simp
      rw [e3] at this
      rw [lt_div_iff₀ (by positivity)]; nlinarith
    have hes : gau (Vr num den) y / Sc = DV num den y * (Z / Sc) := by rw [hDV]; field_simp
    rw [hes] at hr
    rw [hPV']
    constructor
    · calc (fJ num den g : ℝ) / 2 ^ 105 ≤ (EJ num den g : ℝ) / SJ num den := eP
        _ ≤ DV num den y * (Z / Sc) * (1 + 1 / 2 ^ 125) := hr.1
        _ ≤ DV num den y * ((1 + 1 / 2 ^ 97) * (1 + 1 / 2 ^ 125)) := by
            rw [mul_assoc]; gcongr
        _ ≤ DV num den y * (1 + 1 / 2 ^ 86) := by
            apply mul_le_mul_of_nonneg_left _ hD0.le; norm_num
    · have h5 : DV num den y * (1 - 1 / 2 ^ 125) ≤ DV num den y * (Z / Sc) * (1 - 1 / 2 ^ 125) := by
        apply mul_le_mul_of_nonneg_right _ (by norm_num)
        exact le_mul_of_one_le_right hD0.le hZSc1
      have := hr.2
      have h6 : DV num den y * (1 / 2 ^ 125) ≤ 1 / 2 ^ 125 := by
        rw [mul_one_div, div_le_div_iff_of_pos_right (by positivity)]; exact hDle1
      nlinarith

end Rime.Lemmas.Sampler.Analysis
