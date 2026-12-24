import Rime.Proof.Lemmas.Sampler.SAsmDefs
import Rime.Proof.Lemmas.Sampler.SAsmTail
import Rime.Proof.Lemmas.Sampler.SHermBasic

open scoped BigOperators
open Real

namespace Rime.Lemmas.Sampler.S.Asm
open Rime.Lemmas.Sampler

theorem dv_eq (num den : ℕ) (hden : 0 < den) (hnum : 0 < num) :
    DV num den = fun y : ℤ => gN (VV num den) y / ∑' z : ℤ, gN (VV num den) z := by
  funext y
  have hV : 0 < VV num den := by unfold VV; positivity
  have hc : 0 < √(2 * Real.pi * VV num den) := Real.sqrt_pos.2 (by positivity)
  unfold DV gN
  rw [tsum_div_const, div_div_div_cancel_right₀ hc.ne']
  rfl

theorem tail_two {v : ℝ} (hv : 0 < v) (c : ℕ) :
    Summable (fun y : ℤ => if (c : ℤ) < |y| then gN v y else 0) ∧
      ∑' y : ℤ, (if (c : ℤ) < |y| then gN v y else 0) = 2 * ∑' n : ℕ, gN v (((c + 1 : ℕ) : ℝ) + n) := by
  obtain ⟨hf, -⟩ := sum_gN_shift hv 0
  simp only [add_zero] at hf
  have hsum : Summable (fun y : ℤ => if (c : ℤ) < |y| then gN v y else 0) :=
    Summable.of_nonneg_of_le (fun y => by split_ifs <;> simp [gN_nonneg])
      (fun y => by split_ifs <;> simp [gN_nonneg]) hf
  refine ⟨hsum, ?_⟩
  set M : ℕ := c + 1 with hMdef
  have key : ∀ y : ℤ, (if (c : ℤ) < |y| then gN v y else 0) =
      (if (M : ℤ) ≤ y then gN v y else 0) + (if y ≤ -(M : ℤ) then gN v y else 0) := by
    intro y
    have hM : (M : ℤ) = c + 1 := by simp [M]
    by_cases h1 : (M : ℤ) ≤ y
    · have h2 : ¬ y ≤ -(M : ℤ) := by omega
      have h3 : (c : ℤ) < |y| := by rw [abs_of_nonneg (by omega)]; omega
      simp [h1, h2, h3]
    · by_cases h2 : y ≤ -(M : ℤ)
      · have h3 : (c : ℤ) < |y| := by rw [abs_of_neg (by omega)]; omega
        simp [h1, h2, h3]
      · have h3 : ¬ (c : ℤ) < |y| := by rw [not_lt, abs_le]; constructor <;> omega
        simp [h1, h2, h3]
  have s1 : Summable (fun y : ℤ => if (M : ℤ) ≤ y then gN v y else 0) :=
    Summable.of_nonneg_of_le (fun y => by split_ifs <;> simp [gN_nonneg])
      (fun y => by split_ifs <;> simp [gN_nonneg]) hf
  have s2 : Summable (fun y : ℤ => if y ≤ -(M : ℤ) then gN v y else 0) :=
    Summable.of_nonneg_of_le (fun y => by split_ifs <;> simp [gN_nonneg])
      (fun y => by split_ifs <;> simp [gN_nonneg]) hf
  rw [tsum_congr key, s1.tsum_add s2, Analysis.tsum_ge_eq, Analysis.tsum_le_eq]
  have hneg : ∀ n : ℕ, gN v (((-((M : ℤ) + n)) : ℤ) : ℝ) = gN v (((c + 1 : ℕ) : ℝ) + n) := by
    intro n; push_cast; rw [← gN_even]; congr 1; simp [M]
  have hpos : ∀ n : ℕ, gN v ((((M : ℤ) + n) : ℤ) : ℝ) = gN v (((c + 1 : ℕ) : ℝ) + n) := by
    intro n; push_cast; simp [M]
  simp only [hneg, hpos]
  ring

theorem win_Z {V : ℝ} (hV : 496 ≤ V) (B : ℕ) (hB : 0 < B) :
    1 ≤ ∑' z : ℤ, gN V z ∧ ∑' z : ℤ, gN V z ≤ 1 + 1 / 2 ^ 100 ∧
    ∑ y ∈ Finset.Icc (-(B : ℤ)) B, gN V y / ∑' z : ℤ, gN V z ≤ 1 ∧
    1 - ∑ y ∈ Finset.Icc (-(B : ℤ)) B, gN V y / ∑' z : ℤ, gN V z ≤
      ∑' y : ℤ, (if (B : ℤ) < |y| then gN V y else 0) := by
  obtain ⟨hs, h1, h2⟩ := theta_gN hV
  have hV0 : 0 < V := by linarith
  set Z := ∑' z : ℤ, gN V z with hZ
  have hZ0 : 0 < Z := by linarith
  set Wn := Finset.Icc (-(B : ℤ)) B with hWn
  have hSW : ∑ y ∈ Wn, gN V y ≤ Z := hs.sum_le_tsum Wn (fun y _ => gN_nonneg _ _)
  obtain ⟨ht, -⟩ := tail_two hV0 B
  have key : ∀ y : ℤ, gN V y = (if y ∈ Wn then gN V y else 0) + (if (B : ℤ) < |y| then gN V y else 0) := by
    intro y
    by_cases hy : y ∈ Wn
    · have : ¬ (B : ℤ) < |y| := by
        rw [hWn, Finset.mem_Icc] at hy; rw [not_lt, abs_le]; exact hy
      simp [hy, this]
    · have : (B : ℤ) < |y| := by
        rw [hWn, Finset.mem_Icc] at hy; rw [lt_abs]; omega
      simp [hy, this]
  have sW : Summable (fun y : ℤ => if y ∈ Wn then gN V y else 0) :=
    summable_of_ne_finset_zero (s := Wn) (fun y hy => by simp [hy])
  have hsplit : Z = ∑ y ∈ Wn, gN V y + ∑' y : ℤ, (if (B : ℤ) < |y| then gN V y else 0) := by
    rw [hZ, tsum_congr key, sW.tsum_add ht, tsum_eq_sum (s := Wn) (fun y hy => by simp [hy])]
    congr 1
    exact Finset.sum_congr rfl fun y hy => by simp [hy]
  have htail0 : 0 ≤ ∑' y : ℤ, (if (B : ℤ) < |y| then gN V y else 0) :=
    tsum_nonneg fun y => by split_ifs <;> simp [gN_nonneg]
  refine ⟨h1, h2, ?_, ?_⟩
  · rw [← Finset.sum_div, div_le_one hZ0]; exact hSW
  · rw [← Finset.sum_div]
    have e : 1 - (∑ y ∈ Wn, gN V y) / Z = (∑' y : ℤ, (if (B : ℤ) < |y| then gN V y else 0)) / Z := by
      field_simp; linarith [hsplit]
    rw [e, div_le_iff₀ hZ0]
    nlinarith

theorem ff_near (num den : ℕ) (hden : 0 < den) (hP : Par (ladder num den) (4 * VV num den)) (hS : SNear) (g : ℤ)
    (hg : |TT (ladder num den) * (g : ℝ)| ≤ 13 * √(4 * VV num den)) :
    0 < FF num den g ∧ FF num den g ≤ 1.02 * gN (vv num den) g ∧ 0.98 * gN (vv num den) g ≤ FF num den g := by
  set m := ladder num den with hm
  set T := TT m with hT
  have hT0 : 0 < T := by rw [hT]; unfold TT; positivity
  have hU : 0 < UU num den := by
    have h1 := hP.lo; have h2 := hP.a1
    unfold UU; rw [← hm]; nlinarith [sq_nonneg T]
  have hUe : UU num den = T ^ 2 * vv num den := by unfold vv; rw [← hm, ← hT]; field_simp
  have hs := hS m (4 * VV num den) (T * g) hP hg
  have hs' := abs_le.1 hs
  have hFF : FF num den g = gN (vv num den) g * sR m (4 * VV num den) (T * g) := by
    unfold FF Fr
    rw [← hm, ← hT]
    have hUU : 4 * VV num den - (Asum m 1 : ℝ) = T ^ 2 * vv num den := by rw [← hUe]; unfold UU; rw [hm]
    rw [hUU, gN_scale hT0]
    field_simp
  have hv : 0 < vv num den := by unfold vv; rw [← hm, ← hT]; positivity
  have hg0 := gN_pos hv (g : ℝ)
  rw [hFF]
  refine ⟨mul_pos hg0 (by linarith), ?_, ?_⟩
  · rw [mul_comm (1.02 : ℝ)]; exact mul_le_mul_of_nonneg_left (by linarith) hg0.le
  · rw [mul_comm (0.98 : ℝ)]; exact mul_le_mul_of_nonneg_left (by linarith) hg0.le

theorem zeta_bound (num den : ℕ) (hden : 0 < den) (hP : Par (ladder num den) (4 * VV num den)) (hS : SNear) (c : ℕ)
    (hT : ((c : ℝ) + 11) * TT (ladder num den) ≤ 13 * √(4 * VV num den)) (hv1 : 100 ≤ vv num den)
    (hv2 : vv num den ≤ 496) (hcase : c = 255 ∨ 144 * vv num den < ((c : ℝ) + 1) ^ 2) :
    ∑ g ∈ Finset.Icc (-((c : ℤ) + 11)) ((c : ℤ) + 11) \ Finset.Icc (-(c : ℤ)) c, FF num den g ≤
      (if c = 255 then 37.74 / 2 ^ 104 else 0.2 / 2 ^ 104) := by
  set S := Finset.Icc (-((c : ℤ) + 11)) ((c : ℤ) + 11) \ Finset.Icc (-(c : ℤ)) c with hSdef
  set v := vv num den with hvdef
  have hv0 : 0 < v := by linarith
  have hmem : ∀ g ∈ S, (c : ℤ) < |g| ∧ |g| ≤ (c : ℤ) + 11 := by
    intro g hg
    rw [hSdef, Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Icc] at hg
    obtain ⟨⟨h1, h2⟩, h3⟩ := hg
    rcases le_or_gt 0 g with h | h
    · rw [abs_of_nonneg h]; constructor <;> omega
    · rw [abs_of_neg h]; constructor <;> omega
  have hT0 : 0 < TT (ladder num den) := by unfold TT; positivity
  have hF : ∀ g ∈ S, FF num den g ≤ 1.02 * (if (c : ℤ) < |g| then gN v g else 0) := by
    intro g hg
    obtain ⟨h1, h2⟩ := hmem g hg
    have hg' : |TT (ladder num den) * (g : ℝ)| ≤ 13 * √(4 * VV num den) := by
      rw [abs_mul, abs_of_pos hT0]
      have : |(g : ℝ)| ≤ (c : ℝ) + 11 := by
        rw [← Int.cast_abs]; exact_mod_cast h2
      calc TT (ladder num den) * |(g : ℝ)| ≤ TT (ladder num den) * ((c : ℝ) + 11) :=
            mul_le_mul_of_nonneg_left this hT0.le
        _ ≤ 13 * √(4 * VV num den) := by linarith
    rw [if_pos h1]
    exact (ff_near num den hden hP hS g hg').2.1
  obtain ⟨hts, hteq⟩ := tail_two hv0 c
  have hsum : ∑ g ∈ S, FF num den g ≤ 1.02 * (2 * ∑' n : ℕ, gN v (((c + 1 : ℕ) : ℝ) + n)) := by
    calc ∑ g ∈ S, FF num den g ≤ ∑ g ∈ S, 1.02 * (if (c : ℤ) < |g| then gN v g else 0) := Finset.sum_le_sum hF
      _ = 1.02 * ∑ g ∈ S, (if (c : ℤ) < |g| then gN v g else 0) := by rw [Finset.mul_sum]
      _ ≤ 1.02 * ∑' y : ℤ, (if (c : ℤ) < |y| then gN v y else 0) := by
          gcongr
          exact hts.sum_le_tsum S (fun y _ => by split_ifs <;> simp [gN_nonneg])
      _ = 1.02 * (2 * ∑' n : ℕ, gN v (((c + 1 : ℕ) : ℝ) + n)) := by rw [hteq]
  refine hsum.trans ?_
  split_ifs with hc
  · subst hc
    have := (zeta_ii hv1 hv2 (k0 := 256) rfl).2
    have e : (((255 + 1 : ℕ) : ℝ)) = ((256 : ℕ) : ℝ) := by norm_num
    rw [e]; linarith
  · have h144 : 144 * v < (((c + 1 : ℕ) : ℝ)) ^ 2 := by
      rcases hcase with h | h
      · exact absurd h hc
      · push_cast; exact h
    have := (zeta_i hv1 h144).2
    linarith

theorem zN_bound {V : ℝ} (hV : 496 ≤ V) (B : ℕ) (hB : 0 < B)
    (h : 144 * V ≤ (B : ℝ) ^ 2 ∨ (66564 / 496) * V ≤ (B : ℝ) ^ 2) :
    ∑' y : ℤ, (if (B : ℤ) < |y| then gN V y else 0) ≤
      (if 144 * V ≤ (B : ℝ) ^ 2 then 1 / 2 ^ 107 else 10.2 / 2 ^ 104) := by
  split_ifs with h1
  · exact (zN_i hV h1).2
  · rcases h with h | h
    · exact absurd h h1
    · exact (zN_ii hV h).2

end Rime.Lemmas.Sampler.S.Asm
