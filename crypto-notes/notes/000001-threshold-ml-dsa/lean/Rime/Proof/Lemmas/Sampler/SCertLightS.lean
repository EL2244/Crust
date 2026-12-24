import Rime.Proof.Lemmas.Sampler.SCertLight
import Rime.Proof.Lemmas.Sampler.SStmt

open scoped BigOperators Nat

namespace Rime.Lemmas.Sampler.S.Cert
open Rime.Lemmas.Sampler Rime.Lemmas.Sampler.S

set_option exponentiation.threshold 400

theorem par_of (m : List ℕ) (h : parOK m = true) (Va Vb : ℕ)
    (hlo : 124 * (2 ^ (m.length + 1)) ^ 2 ≤ 4 * Va) (hhi : 4 * Vb ≤ 496 * (2 ^ (m.length + 1)) ^ 2)
    (V : ℝ) (hVa : (Va : ℝ) ≤ V) (hVb : V ≤ Vb) : Par m (4 * V) := by
  simp only [parOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hj1, hj12⟩, hpos⟩, h14⟩, hev⟩, ha1⟩, hmlo⟩, hmhi⟩, hlen⟩, hd⟩ := h
  have hT : TT m = ((2 ^ (m.length + 1) : ℕ) : ℝ) := by unfold TT; push_cast; ring
  refine ⟨hj1, hj12, fun l hl => hpos l hl, ?_, Nat.dvd_of_mod_eq_zero hev, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l
    rw [List.getD_eq_getElem?_getD]
    rcases hx : m[l]? with _ | x
    · simp
    · simpa using h14 x (List.mem_of_getElem? hx)
  · rw [hT]
    have : ((124 * (2 ^ (m.length + 1)) ^ 2 : ℕ) : ℝ) ≤ ((4 * Va : ℕ) : ℝ) := by exact_mod_cast hlo
    push_cast at this ⊢; linarith
  · rw [hT]
    have : ((4 * Vb : ℕ) : ℝ) ≤ ((496 * (2 ^ (m.length + 1)) ^ 2 : ℕ) : ℝ) := by exact_mod_cast hhi
    push_cast at this ⊢; linarith
  · rw [hT]
    have := (Int.cast_le (R := ℝ)).2 ha1
    push_cast at this ⊢; exact this
  · rw [hT]; exact_mod_cast hmlo
  · rw [hT]
    have : ((10 * mu m 0 m.length : ℕ) : ℝ) ≤ ((51 * 2 ^ (m.length + 1) : ℕ) : ℝ) := by exact_mod_cast hmhi
    push_cast at this ⊢; linarith
  · intro r
    unfold dR
    by_cases hr : r < 11
    · obtain ⟨h0, h1⟩ := hd r hr
      rw [hT]
      constructor
      · exact_mod_cast h0
      · have := (Rat.cast_le (K := ℝ)).2 h1
        push_cast at this ⊢; exact this
    · have e1 : (dQ m).getD r 0 = 0 := List.getD_eq_default _ _ (by omega)
      have e2 : dMax r = 0 := by
        unfold dMax; exact List.getD_eq_default _ _ (by simp; omega)
      rw [e1, e2]; simp

theorem eN1024 : 32732392372 ^ 100 * 2 ^ 9607 ≤ 2 ^ 13100 := by decide +kernel
theorem eN2048 : 56205801485 ^ 100 * 2 ^ 9529 ≤ 2 ^ 13100 := by decide +kernel
theorem eN16384 : 408062731903 ^ 100 * 2 ^ 9243 ≤ 2 ^ 13100 := by decide +kernel

theorem le_rpow_of (p e : ℕ) (r : ℝ) (hr : r * 100 = -(e : ℝ)) (h : p ^ 100 * 2 ^ e ≤ 2 ^ 13100) :
    (p : ℝ) / 2 ^ 131 ≤ (2 : ℝ) ^ r := by
  have hx : (0 : ℝ) ≤ (p : ℝ) / 2 ^ 131 := div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _)
  have hy : (0 : ℝ) ≤ (2 : ℝ) ^ r := Real.rpow_nonneg (by norm_num) r
  rw [← pow_le_pow_iff_left₀ hx hy (by norm_num : (100 : ℕ) ≠ 0)]
  rw [← Real.rpow_natCast ((2 : ℝ) ^ r) 100, ← Real.rpow_mul (by norm_num)]
  have he : r * ((100 : ℕ) : ℝ) = -(e : ℝ) := by push_cast; exact hr
  rw [he, Real.rpow_neg (by norm_num), Real.rpow_natCast, div_pow, ← pow_mul]
  have h' : ((p ^ 100 * 2 ^ e : ℕ) : ℝ) ≤ ((2 ^ (131 * 100) : ℕ) : ℝ) := Nat.cast_le.mpr h
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat] at h'
  rw [div_le_iff₀ (pow_pos (by norm_num) _), inv_mul_eq_div, le_div_iff₀ (pow_pos (by norm_num) _)]
  exact h'

theorem epsNum_le (a : ℕ) (ha : a ∈ ({1024, 2048, 16384} : Finset ℕ)) :
    (epsNum a : ℝ) / 2 ^ 131 ≤ epsS a := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  · have e1 : epsNum 1024 = 32732392372 := rfl
    have e2 : epsS 1024 = (2 : ℝ) ^ (-96.07 : ℝ) := by unfold epsS; simp
    rw [e1, e2]; exact le_rpow_of _ 9607 _ (by norm_num) eN1024
  · have e1 : epsNum 2048 = 56205801485 := rfl
    have e2 : epsS 2048 = (2 : ℝ) ^ (-95.29 : ℝ) := by unfold epsS; simp
    rw [e1, e2]; exact le_rpow_of _ 9529 _ (by norm_num) eN2048
  · have e1 : epsNum 16384 = 408062731903 := rfl
    have e2 : epsS 16384 = (2 : ℝ) ^ (-92.43 : ℝ) := by unfold epsS; simp
    rw [e1, e2]; exact le_rpow_of _ 9243 _ (by norm_num) eN16384

theorem light_sound (m : List ℕ) (S Mx : List ℕ) (rows : List (ℕ × ℕ)) (hS : SumsOK m S Mx)
    (h : light m S Mx rows = true) : ∀ p ∈ rows, CertAt m p.1 p.2 := by
  intro p hp V hVa hVb
  unfold light at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hpar, hrows⟩ := h
  have hr := hrows p hp
  unfold rowOK at hr
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hr
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, hlo⟩, hhi⟩, hab⟩, hs0⟩, hs⟩, hc1⟩, hc2⟩, hc3⟩ := hr
  have hchi := chiR_le m S Mx hS p.1 h0 V hVa
  have hdb := dbR_le m S Mx hS p.1 hs0 hs V hVa
  refine ⟨par_of m hpar p.1 p.2 hlo hhi V hVa hVb, ?_, ?_, ?_⟩
  · have h1 : ((1001 * chiU S p.1 + 1000 * 2 ^ 146 : ℕ) : ℝ) ≤ ((1000 * 2 ^ 164 : ℕ) : ℝ) := Nat.cast_le.mpr hc1
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h1
    calc 1.001 * chiR m (4 * V) + 1 / 2 ^ 118 ≤ 1.001 * ((chiU S p.1 : ℝ) / 2 ^ 264) + 1 / 2 ^ 118 := by
          linarith
      _ = (1001 * (chiU S p.1 : ℝ) + 1000 * 2 ^ 146) / (1000 * 2 ^ 264) := by ring
      _ ≤ (1000 * 2 ^ 164) / (1000 * 2 ^ 264) := div_le_div_of_nonneg_right h1 (by norm_num)
      _ = 1 / 2 ^ 100 := by norm_num
  · have h1 : ((dbU m Mx p.1 + 2 ^ 99 + 2 ^ 134 : ℕ) : ℝ) ≤ ((2 ^ 141 : ℕ) : ℝ) := Nat.cast_le.mpr hc2
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h1
    calc dbR m (4 * V) (Xw m (4 * V)) + 1 / 2 ^ 65 ≤ (dbU m Mx p.1 : ℝ) / 2 ^ 164 + 1 / 2 ^ 65 := by linarith
      _ = ((dbU m Mx p.1 : ℝ) + 2 ^ 99 + 2 ^ 134) / 2 ^ 164 - 1 / 2 ^ 30 := by ring
      _ ≤ 2 ^ 141 / 2 ^ 164 - 1 / 2 ^ 30 := by
          have := div_le_div_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 2 ^ 164); linarith
      _ = 1 / 2 ^ 23 - 1 / 2 ^ 30 := by norm_num
  · intro a ha
    have he := epsNum_le a ha
    have ha' : a ∈ ([1024, 2048, 16384] : List ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha; simp; omega
    have h2 : ((a * 1007 * (1001 * chiU S p.1 + 1000 * 2 ^ 146) + 2000000 * a * 2 ^ 150 +
        2002000 * linOf m.length p.2 * 2 ^ 160 : ℕ) : ℝ) ≤ ((2000000 * epsNum a * 2 ^ 133 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (hc3 a ha')
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at h2
    have hapos : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    set U : ℝ := (chiU S p.1 : ℝ)
    set Lh : ℝ := (linOf m.length p.2 : ℝ)
    calc (a : ℝ) / 2 * 1.007 * (1.001 * chiR m (4 * V) + 1 / 2 ^ 118) + (a : ℝ) / 2 ^ 114 + 1.001 * Lh / 2 ^ 104
        ≤ (a : ℝ) / 2 * 1.007 * (1.001 * (U / 2 ^ 264) + 1 / 2 ^ 118) + (a : ℝ) / 2 ^ 114 + 1.001 * Lh / 2 ^ 104 := by
          have : (a : ℝ) / 2 * 1.007 * 1.001 * chiR m (4 * V) ≤ (a : ℝ) / 2 * 1.007 * 1.001 * (U / 2 ^ 264) :=
            mul_le_mul_of_nonneg_left hchi (by positivity)
          linarith
      _ = ((a : ℝ) * 1007 * (1001 * U + 1000 * 2 ^ 146) + 2000000 * a * 2 ^ 150 + 2002000 * Lh * 2 ^ 160) /
            (2000000 * 2 ^ 264) := by ring
      _ ≤ (2000000 * (epsNum a : ℝ) * 2 ^ 133) / (2000000 * 2 ^ 264) := div_le_div_of_nonneg_right h2 (by norm_num)
      _ = (epsNum a : ℝ) / 2 ^ 131 := by ring
      _ ≤ epsS a := he

end Rime.Lemmas.Sampler.S.Cert
