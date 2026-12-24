import Rime.Proof.Lemmas.Sampler.SFixD2
import Rime.Proof.Lemmas.Sampler.SFixE
import Rime.Proof.Lemmas.Sampler.SFixH
import Rime.Proof.Lemmas.Sampler.SFixP

open scoped BigOperators

namespace Rime.Lemmas.Sampler.S.Fix
open Rime.Lemmas.Sampler Rime.Lemmas.Sampler.S

theorem getD_map_range256 (f : ℕ → ℤ) (g : ℕ) (hg : g < 256) : ((List.range 256).map f).getD g 0 = f g := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hg]; rfl

theorem exp_ge_two_pow {x : ℝ} (hx : x ≤ 72.6) : 1 / (2 : ℝ) ^ 105 ≤ Real.exp (-x) := by
  have h1 : Real.exp (105 * Real.log 2) = 2 ^ 105 := by
    rw [show (105 : ℝ) * Real.log 2 = ((105 : ℕ) : ℝ) * Real.log 2 by norm_num, ← Real.log_pow,
      Real.exp_log (by positivity)]
  have h2 := Real.log_two_gt_d9
  have h3 : Real.exp (-(105 * Real.log 2)) ≤ Real.exp (-x) := Real.exp_le_exp.2 (by nlinarith)
  rw [Real.exp_neg, h1] at h3
  rw [one_div]; exact h3

theorem Asum_nonneg' (m : List ℕ) (r : ℕ) : (0 : ℝ) ≤ (Asum m r : ℝ) := by
  have : (0 : ℤ) ≤ Asum m r := by
    unfold Asum
    apply List.sum_nonneg
    intro x hx
    simp only [List.mem_map, List.mem_range] at hx
    obtain ⟨l, _, rfl⟩ := hx
    positivity
  exact_mod_cast this

theorem fin_est {K E S e s x : ℝ} (hK0 : 0 < K) (hKbig : 2 ^ 47 ≤ K) (hE0 : 0 < E) (hElo : 1 / 2 ^ 105 ≤ E)
    (he : |e - K * E| ≤ 2 ^ 17 + 2 ^ 25 * E) (hs : |s - K * S| ≤ 2 ^ 40) (hS : |S| ≤ 1.02)
    (hx1 : x ≤ e * s / K) (hx2 : e * s / K - 1 < x) : |x - K * (E * S)| ≤ 2 ^ 127 * E := by
  have hsK : |s| / K ≤ 1.03 := by
    have e1 : |s| ≤ |K * S| + |s - K * S| := by
      calc |s| = |K * S + (s - K * S)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    rw [abs_mul, abs_of_pos hK0] at e1
    rw [div_le_iff₀ hK0]; nlinarith
  have key : |e * s / K - K * (E * S)| ≤ (2 ^ 17 + 2 ^ 25 * E) * 1.03 + E * 2 ^ 40 := by
    have eq : e * s / K - K * (E * S) = (e - K * E) * (s / K) + E * (s - K * S) := by
      field_simp; ring
    rw [eq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_div, abs_of_pos hK0, abs_of_pos hE0]
    gcongr
  have hfin : 1 + ((2 ^ 17 + 2 ^ 25 * E) * 1.03 + E * 2 ^ 40) ≤ 2 ^ 127 * E := by
    have : (2 : ℝ) ^ 22 ≤ 2 ^ 127 * E := by
      have h := mul_le_mul_of_nonneg_left hElo (by positivity : (0 : ℝ) ≤ 2 ^ 127)
      have : (2 : ℝ) ^ 127 * (1 / 2 ^ 105) = 2 ^ 22 := by norm_num
      linarith
    nlinarith
  rw [abs_le] at key ⊢; constructor <;> linarith

theorem fixErr : FixErr := by
  intro num den hden hP
  obtain ⟨m, hm⟩ : ∃ m, m = ladder num den := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = 4 * ((num : ℝ) / den) := ⟨_, rfl⟩
  rw [← hm, ← hW] at hP
  unfold FixAt
  simp only []
  rw [← hm, ← hW, pMap num den m hden]
  refine ⟨by simp, fun g hg => ⟨fun hcut => ?_, fun hcut => ?_⟩⟩
  swap
  · rw [getD_map_range256 _ g hg, hcut]; rfl
  rw [getD_map_range256 _ g hg, if_pos hcut]
  have hT := TT_pos m
  have hT2 : TT m ^ 2 = 4 * (4 : ℝ) ^ m.length := by
    unfold TT; rw [← pow_mul, mul_comm, pow_mul, pow_succ]; norm_num; ring
  have hlo := hP.lo
  have hhi := hP.hi
  have ha1 := hP.a1
  have hA0 := Asum_nonneg' m 1
  obtain ⟨v, hv⟩ : ∃ v, v = vC num den m := ⟨_, rfl⟩
  have hvW : W - (Asum m 1 : ℝ) = TT m ^ 2 * v := by rw [hv, vC, ← hW]; field_simp
  have hv123 : 123 ≤ v := by
    have : TT m ^ 2 * 123 ≤ TT m ^ 2 * v := by rw [← hvW]; nlinarith
    exact le_of_mul_le_mul_left this (by positivity)
  have hv496 : v ≤ 496 := by
    have : TT m ^ 2 * v ≤ TT m ^ 2 * 496 := by rw [← hvW]; nlinarith
    exact le_of_mul_le_mul_left this (by positivity)
  have hv0 : 0 < v := by linarith
  have hcutR : (g : ℝ) ^ 2 * TT m ^ 2 ≤ 144 * W := by
    have h1 : g ^ 2 * 4 ^ m.length * den ≤ 144 * num := by simpa [inCut] using hcut
    have h2 : ((g : ℝ) ^ 2 * 4 ^ m.length * den) ≤ 144 * num := by exact_mod_cast h1
    have hd : (0 : ℝ) < den := by exact_mod_cast hden
    rw [hT2, hW]
    have e1 : (g : ℝ) ^ 2 * (4 * 4 ^ m.length) = 4 * ((g : ℝ) ^ 2 * 4 ^ m.length * den) / den := by field_simp
    have e2 : 144 * (4 * ((num : ℝ) / den)) = 4 * (144 * num) / den := by field_simp
    rw [e1, e2]
    exact div_le_div_of_nonneg_right (by linarith) hd.le
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hTT : 0 < TT m ^ 2 := by positivity
  have hA1T : (Asum m 1 : ℝ) ≤ TT m ^ 2 := ha1
  have hgv : (g : ℝ) ≤ 1.09 * v := by
    have hvV : TT m ^ 2 * v ≥ W - TT m ^ 2 := by rw [← hvW]; linarith
    nlinarith [sq_nonneg ((g : ℝ) - 1.09 * v), sq_nonneg ((g : ℝ) + 1.09 * v), mul_pos hTT hv0]
  have hEx : (g : ℝ) ^ 2 / (2 * v) ≤ 72.6 := by
    rw [div_le_iff₀ (by positivity)]
    have hvV : TT m ^ 2 * v ≥ W - TT m ^ 2 := by rw [← hvW]; linarith
    nlinarith [mul_pos hTT hv0]
  have hexp : -(TT m * g) ^ 2 / (2 * (W - (Asum m 1 : ℝ))) = -(g : ℝ) ^ 2 / (2 * v) := by
    rw [hvW]; field_simp
  rw [hexp]
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (-(g : ℝ) ^ 2 / (2 * v)) := ⟨_, rfl⟩
  rw [← hE]
  have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
  have hElo : 1 / (2 : ℝ) ^ 105 ≤ E := by
    rw [hE, show -(g : ℝ) ^ 2 / (2 * v) = -((g : ℝ) ^ 2 / (2 * v)) by ring]
    exact exp_ge_two_pow hEx
  have hw := wErr num den m hden (by rw [← hv]; exact hv0)
  rw [← hv] at hw
  have he := eErr (wInv num den m) v hv123 hv496 hw g (by omega)
  rw [← hE] at he
  have hdr : ∀ r, 0 ≤ dR m r / TT m ^ (2 * r) ∧ dR m r / TT m ^ (2 * r) ≤ (dMax r : ℝ) := by
    intro r
    have := hP.d r
    have hp : 0 < TT m ^ (2 * r) := by positivity
    exact ⟨div_nonneg this.1 hp.le, by rw [div_le_iff₀ hp]; exact this.2⟩
  have hs := hErr (wInv num den m) (dList m) g v (fun r => dR m r / TT m ^ (2 * r)) hv123 hv496 hw hgv
    (dErr m hP.d) hdr (by simp [(dHead m).2.2.1])
  have hsR : ∑ r ∈ Finset.range 11, (-1) ^ r * (dR m r / TT m ^ (2 * r)) * psi v (g : ℝ) (2 * r) =
      sR m W (TT m * g) := by
    unfold sR
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hvW, psi_scale hT.ne' hv0.ne']
    field_simp
  rw [hsR] at hs
  obtain ⟨S, hS⟩ : ∃ S, S = sR m W (TT m * g) := ⟨_, rfl⟩
  rw [← hS] at hs ⊢
  have hSn : |S - 1| ≤ 1 / 50 := by
    rw [hS]
    apply sNear m W _ hP
    have hW0 : 0 ≤ W := by nlinarith
    have hsq : (TT m * g) ^ 2 ≤ (13 * √W) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hW0]; nlinarith
    have h13 : 0 ≤ 13 * √W := by positivity
    have hTg : 0 ≤ TT m * g := by positivity
    rw [abs_of_nonneg hTg]
    nlinarith
  have hSabs : |S| ≤ 1.02 := by
    rw [abs_le] at hSn ⊢; constructor <;> linarith
  have hx := fin_est (K := 2 ^ 256) (E := E) (S := S) (by positivity) (by norm_num) hE0 hElo he hs hSabs
    (Analysis.mulF_le _ _) (Analysis.lt_mulF _ _)
  by_cases hg0' : g = 0
  · subst hg0'
    simp only [if_true]
    push_cast
    calc _ = |((mulF (Analysis.ea (qExp (wInv num den m)) (mulF (qExp (wInv num den m)) (qExp (wInv num den m))) 0).1
            (sHerm (wInv num den m) (dList m) 0) : ℤ) : ℝ) - 2 ^ 256 * (E * S)| := by ring_nf
      _ ≤ 2 ^ 127 * E := hx
      _ ≤ 2 ^ 128 * E := by nlinarith
  · simp only [hg0', if_false]
    push_cast
    rw [show ∀ a b : ℝ, a * 2 - b * 2 * (E * S) = 2 * (a - b * (E * S)) by intros; ring, abs_mul, abs_two]
    nlinarith [hx]

end Rime.Lemmas.Sampler.S.Fix
