import Rime.Proof.Lemmas.Sampler.SAsmAbs
import Rime.Proof.Lemmas.Sampler.SAsmCells
import Rime.Proof.Lemmas.Sampler.SAsmCnt
import Rime.Proof.Lemmas.Sampler.SAsmGauss
import Rime.Proof.Lemmas.Sampler.SAsmStruct

open scoped BigOperators

namespace Rime.Lemmas.Sampler.S.Asm
open Rime.Lemmas.Sampler

theorem two_rpow_neg23 : (2 : ℝ) ^ (-23 : ℝ) = 1 / 2 ^ 23 := by
  rw [Real.rpow_neg (by norm_num), one_div]
  norm_num

theorem asm_of (hS : SNear) (_hL : LadEx) : Asm := by
  intro num den hden hP hW hFix chi db hCore hchi hdb Vb hVb a ha1 ha2 eps heps
  obtain ⟨N, rfl⟩ : ∃ N, a = N + 2 := ⟨a - 2, by omega⟩
  obtain ⟨⟨hV0lo, hV0hi, hv1, hv2, hVV, hU, hWT, hUT, hnum⟩, ⟨hcT, hcT11, hk1c, hck1, hk1sq⟩,
    ⟨hcase, hcor, hcut451, h5⟩, ⟨hB, hh3, h2h, hh10⟩⟩ := cnt_facts num den hden hP
  set m := ladder num den with hmdef
  set c := cutN num den with hcdef
  set B := bound num den with hBdef
  have hm : 2 ∣ m.getD 0 0 := hP.even
  have hΔ : (0 : ℤ) < 2 ^ m.length := by positivity
  have hh0 : 0 ≤ half m := le_trans (by positivity) hh3
  have hB0 : 0 < B := by
    rw [hB]; have : (0 : ℤ) ≤ 2 ^ jj num den * (c : ℤ) := by positivity
    have : (0 : ℤ) < 3 * 2 ^ jj num den := by positivity
    linarith
  set Bn := B.toNat with hBn
  have hBnB : (Bn : ℤ) = B := Int.toNat_of_nonneg hB0.le
  set Wn := Finset.Icc (-B) B with hWn
  set Gc := Finset.Icc (-(c : ℤ)) c with hGc
  set Gr := Finset.Icc (-((c : ℤ) + 11)) ((c : ℤ) + 11) with hGr
  set V := VV num den with hVdef
  set Z := ∑' z : ℤ, gN V z with hZ
  obtain ⟨hFpos, hr, hwup, he, he2, he1, hrS⟩ := cells_bounds num den hden hP hFix hW hS
    ⟨hV0lo, hV0hi, hv1, hv2⟩ ⟨hU, hUT, hWT⟩ ⟨hk1c, hck1, hk1sq⟩ hcT11 h5
  have hWnB : Wn = Finset.Icc (-(Bn : ℤ)) Bn := by rw [hBnB]
  obtain ⟨hZ1, hZ2, hDW, hzN⟩ := win_Z hVV Bn (by omega)
  rw [← hWnB] at hDW hzN
  set Δr : ℝ := (2 : ℝ) ^ m.length with hΔr
  have hΔr0 : 0 < Δr := by positivity
  have hTT : TT m = 2 * Δr := by rw [hΔr]; unfold TT; rw [pow_succ]; ring
  have hVΔ : V = Δr ^ 2 * V0 num den := by
    have h1 : 4 * V = (2 * Δr) ^ 2 * V0 num den := by rw [← hTT]; exact hWT
    have e : (2 * Δr) ^ 2 * V0 num den = 4 * (Δr ^ 2 * V0 num den) := by ring
    linarith only [h1, e]
  have hB' : B = 2 ^ m.length * (c : ℤ) + half m := hB
  have hBr : (Bn : ℝ) = Δr * c + (half m : ℝ) := by
    have : ((Bn : ℤ) : ℝ) = ((2 ^ m.length * (c : ℤ) + half m : ℤ) : ℝ) := by rw [hBnB, hB']
    push_cast at this; rw [hΔr]; exact_mod_cast this
  have hh3r : 3 * Δr ≤ (half m : ℝ) := by
    have : ((3 * 2 ^ jj num den : ℤ) : ℝ) ≤ ((half m : ℤ) : ℝ) := by exact_mod_cast hh3
    push_cast at this; rw [hΔr]; exact this
  have hBsq1 : c < 255 → 144 * V ≤ (Bn : ℝ) ^ 2 := by
    intro hc
    have h1 := hcase hc
    have h2 : Δr * ((c : ℝ) + 1) ≤ (Bn : ℝ) := by rw [hBr]; linarith only [hh3r, hΔr0]
    have h3 : 0 ≤ Δr * ((c : ℝ) + 1) := by positivity
    have h4 : (Δr * ((c : ℝ) + 1)) ^ 2 ≤ (Bn : ℝ) ^ 2 := pow_le_pow_left₀ h3 h2 2
    have h5 := mul_le_mul_of_nonneg_left h1.le (sq_nonneg Δr)
    have e : (Δr * ((c : ℝ) + 1)) ^ 2 = Δr ^ 2 * ((c : ℝ) + 1) ^ 2 := by ring
    rw [hVΔ]; linarith only [h4, h5, e]
  have hBsq : 144 * V ≤ (Bn : ℝ) ^ 2 ∨ (66564 / 496) * V ≤ (Bn : ℝ) ^ 2 := by
    rcases hcor with h | h
    · right
      have hc : (c : ℝ) = 255 := by exact_mod_cast h
      have h2 : 258 * Δr ≤ (Bn : ℝ) := by rw [hBr, hc]; linarith
      have h4 : (258 * Δr) ^ 2 ≤ (Bn : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
      have h5 := mul_le_mul_of_nonneg_left hV0hi (sq_nonneg Δr)
      have e : (258 * Δr) ^ 2 = 66564 * Δr ^ 2 := by ring
      rw [hVΔ]; linarith only [h4, h5, e]
    · left; exact hBsq1 h
  have hzNb := zN_bound hVV Bn (by omega) hBsq
  set zN : ℝ := if 144 * V ≤ (Bn : ℝ) ^ 2 then 1 / 2 ^ 107 else 10.2 / 2 ^ 104 with hzNdef
  set zeta : ℝ := if c = 255 then 37.74 / 2 ^ 104 else 0.2 / 2 ^ 104 with hzetadef
  have hcase' : c = 255 ∨ 144 * vv num den < ((c : ℝ) + 1) ^ 2 := by
    rcases hcor with h | h
    · left; exact h
    · right; have := hcase h; linarith only [this, hv2]
  have hz := zeta_bound num den hden hP hS c hcT11 (by linarith) (by linarith) hcase'
  have hmu : (mu m 0 m.length : ℝ) = 2 * (half m : ℝ) := by
    have : ((mu m 0 m.length : ℤ) : ℝ) = ((2 * half m : ℤ) : ℝ) := by rw [h2h]
    push_cast at this; linarith
  have hXw : ∀ y ∈ Wn, |2 * (y : ℝ)| ≤ Xw m (4 * V) := by
    intro y hy
    rw [hWn, Finset.mem_Icc] at hy
    have hy' : |(y : ℝ)| ≤ (Bn : ℝ) := by
      have : |y| ≤ B := abs_le.2 ⟨hy.1, hy.2⟩
      rw [← hBnB] at this; exact_mod_cast this
    unfold Xw
    rw [abs_mul, abs_two, hmu]
    have hcT' : (c : ℝ) * (2 * Δr) ≤ 12 * √(4 * V) := by rw [← hTT]; exact hcT
    rw [hBr] at hy'
    linarith only [hy', hcT']
  have hgN : ∀ y : ℤ, 0 < gN V y := fun y => div_pos (Real.exp_pos _) (Real.sqrt_pos.2 (by positivity))
  have hc1 : ∀ y ∈ Wn, |Po m V y - gN V y| ≤ db * gN V y := fun y hy => hCore.1 y (hXw y hy)
  have hc2 : ∑ y ∈ Wn, (Po m V y - gN V y) ^ 2 / gN V y ≤ chi := hCore.2 Wn hXw
  have hdb0 : 0 ≤ db := by
    have h0 : (0 : ℤ) ∈ Wn := by rw [hWn, Finset.mem_Icc]; constructor <;> linarith
    have h1 := le_trans (abs_nonneg _) (hc1 0 h0)
    by_contra hneg
    have : db * gN V (0 : ℤ) < 0 := mul_neg_of_neg_of_pos (not_le.mp hneg) (hgN 0)
    linarith
  have hP0 : ∀ y, 0 ≤ PV (blk num den) y := fun y => by
    unfold PV; exact div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)
  have hPW : ∀ y ∉ Wn, PV (blk num den) y = 0 := fun y hy => by
    rw [pv_cut num den hden hW hFix h5 y]
    exact Finset.sum_eq_zero fun g hg => by rw [kz_cell_out m hm c B hB' g hg y hy, mul_zero]
  have hKc : ∀ g ∈ Gc, ∑ y ∈ Wn, Kz m (y - 2 ^ m.length * g) = 1 := fun g hg =>
    kz_cell_win m hm c B hh0 hB' g hg
  have hPs : ∑ y ∈ Wn, PV (blk num den) y = 1 := by
    rw [Finset.sum_congr rfl (fun y _ => pv_cut num den hden hW hFix h5 y), Finset.sum_comm]
    rw [Finset.sum_congr rfl (fun g hg => by rw [← Finset.mul_sum, hKc g hg, mul_one])]
    exact wc_sum num den hW hFix h5
  have hFr : ∀ g ∈ Gr, 0 < FF num den g := by
    intro g hg
    rw [hGr, Finset.mem_Icc] at hg
    refine (ff_near num den hden hP hS g ?_).1
    have hg' : |(g : ℝ)| ≤ (c : ℝ) + 11 := by
      have : |g| ≤ (c : ℤ) + 11 := abs_le.2 ⟨by linarith, hg.2⟩
      exact_mod_cast this
    rw [abs_mul, abs_of_pos (by rw [hTT]; positivity : (0 : ℝ) < TT m)]
    calc TT m * |(g : ℝ)| ≤ TT m * ((c : ℝ) + 11) :=
          mul_le_mul_of_nonneg_left hg' (by rw [hTT]; positivity)
      _ = ((c : ℝ) + 11) * TT m := by ring
      _ ≤ 13 * √(4 * VV num den) := hcT11
  have hzeta' : zeta ≤ 1 / 2 ^ 96 := by rw [hzetadef]; split_ifs <;> norm_num
  have hzN'' : zN ≤ 1 / 2 ^ 96 := by rw [hzNdef]; split_ifs <;> norm_num
  have hlin : 43 / 2 ^ 104 + 1.0001 * zeta + zN ≤ (linOf m.length Vb : ℝ) / 2 ^ 104 := by
    unfold linOf
    split_ifs with hV451
    · have hc255 : c < 255 := hcut451 Vb hVb hV451
      have hz0 : zeta = 0.2 / 2 ^ 104 := by rw [hzetadef, if_neg (by omega)]
      have hn0 : zN = 1 / 2 ^ 107 := by rw [hzNdef, if_pos (hBsq1 hc255)]
      rw [hz0, hn0]; norm_num
    · have hz0 : zeta ≤ 37.74 / 2 ^ 104 := by rw [hzetadef]; split_ifs <;> norm_num
      have hn0 : zN ≤ 10.2 / 2 ^ 104 := by rw [hzNdef]; split_ifs <;> norm_num
      have : (43 / 2 ^ 104 : ℝ) + 1.0001 * (37.74 / 2 ^ 104) + 10.2 / 2 ^ 104 ≤ ((94 : ℕ) : ℝ) / 2 ^ 104 := by
        norm_num
      linarith
  have heps' : ((N + 2 : ℕ) : ℝ) / 2 * 1.007 * chi + ((N + 2 : ℕ) : ℝ) / 2 ^ 114 +
      1.001 * (43 / 2 ^ 104 + 1.0001 * zeta + zN) ≤ eps := by
    have h1 : 1.001 * (43 / 2 ^ 104 + 1.0001 * zeta + zN) ≤ 1.001 * (linOf m.length Vb : ℝ) / 2 ^ 104 := by
      have := mul_le_mul_of_nonneg_left hlin (by norm_num : (0 : ℝ) ≤ 1.001)
      rw [mul_div_assoc]; exact this
    linarith
  have hzN : 1 - ∑ y ∈ Wn, gN V y / Z ≤ zN := le_trans hzN hzNb
  have key := abs_close N (by omega) (by omega) Wn Gc Gr (2 ^ m.length) (Kz m) (PV (blk num den)) (Po m V)
    (fun y : ℤ => gN V y) (FF num den) (wc num den) (eA num den) (rA num den) (lamA num den) Z chi db zN zeta
    (1 / 2 ^ 122) (1 / 2 ^ 90) (43 / 2 ^ 104) eps
    (kz_nonneg m) (fun g _ => kz_win_le m Wn _) hKc (Finset.Icc_subset_Icc (by omega) (by omega)) hFr
    (fun y hy => po_win num den hm c B hB' hh10 y hy) (fun y _ => pv_cut num den hden hW hFix h5 y)
    hP0 hPW hPs (fun g _ => wc_split num den g) hr hwup he he2 he1 hrS hz hgN hc1 hc2 hZ1 hZ2 hDW hzN
    hchi hdb0 hdb le_rfl le_rfl (by norm_num) hzeta' hzN'' heps'
  refine ⟨?_, fun y => ?_⟩
  · rw [dv_eq num den hden hnum]; exact key.1
  · rw [dv_eq num den hden hnum, two_rpow_neg23]; exact key.2 y

end Rime.Lemmas.Sampler.S.Asm
