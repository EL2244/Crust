import Rime.Proof.Lemmas.Sampler.AnalysisMain
import Rime.Proof.Lemmas.Sampler.SAsm
import Rime.Proof.Lemmas.Sampler.SCertAll
import Rime.Proof.Lemmas.Sampler.SCoreAll
import Rime.Proof.Lemmas.Sampler.SFix
import Rime.Proof.Lemmas.Sampler.SGlue
import Rime.Proof.Lemmas.Sampler.SKSerAll
import Rime.Proof.Lemmas.Sampler.SOrder

namespace Rime.Lemmas.Sampler.S
open Rime.Lemmas.Sampler

theorem cert_all : ∀ r ∈ Cert.table, CertAt r.1 r.2.1 r.2.2 := Cert.cert_all_of (K.heavy_sound_of K.partB)

theorem theoremS_all (num den : ℕ) (hden : 0 < den) (hlo : den ≤ 4 * num) (hhi : num ≤ 496 * 4 ^ 12 * den)
    (a : ℕ) (ha : a ∈ ({1024, 2048, 16384} : Finset ℕ)) :
    SampClose num den a (epsS a) ((2 : ℝ) ^ (-23 : ℝ)) := by
  by_cases h : num ≤ 496 * den
  · have hV : (0 : ℝ) < (num : ℝ) / den := by
      have : 0 < num := by omega
      positivity
    have ha' : 1024 ≤ a ∧ a ≤ 16384 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      omega
    have h0 : SampClose num den ((16384 : ℕ) : ℝ) ((2 : ℝ) ^ (-96.07 : ℝ)) ((2 : ℝ) ^ (-23 : ℝ)) := by
      rw [Nat.cast_ofNat]; exact Analysis.theoremS_j0 num den hden hlo h
    have h1 := sampClose_order (DV_pos (Analysis.gau_summable hV)) (by omega) ha'.2 h0
    refine Analysis.SampClose.mono ?_ h1 ?_ le_rfl
    · have : (1024 : ℝ) ≤ a := by exact_mod_cast ha'.1
      linarith
    · unfold epsS
      split_ifs
      · exact le_rfl
      · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      · exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  · exact jge1_of core Fix.fixErr (Asm.asm_of Fix.sNear ladEx) cert_all num den hden (Nat.not_le.1 h) hhi a ha

theorem theoremS16384 : TheoremS16384 := fun num den hden hlo hhi => by
  have h := theoremS_all num den hden hlo hhi 16384 (by simp)
  rw [Nat.cast_ofNat] at h
  simpa only [epsS, show ¬ (16384 : ℕ) = 1024 by norm_num, show ¬ (16384 : ℕ) = 2048 by norm_num, if_false] using h

end Rime.Lemmas.Sampler.S
