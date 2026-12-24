import Moulin.Proof.Renyi.HTabAsm3
import Moulin.Proof.Renyi.HTabExp

open Finset

namespace Moulin.Proof.Renyi.H.Asm
open Moulin.Proof.Renyi.H.Htab

lemma absd_sq (s c : ℕ) : ((((s - c) + (c - s) : ℕ) : ℝ)) ^ 2 = ((s : ℝ) - c) ^ 2 := by
  rcases le_total s c with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h]; ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h]

set_option maxRecDepth 100000 in
lemma Elist_ge (P q r0 : ℕ) (a : ℝ) (hr : Real.exp a * 2 ^ P ≤ r0) (hq : Real.exp (2 * a) * 2 ^ P ≤ q)
    (s : ℕ) (hs : s ≤ 2 * T) :
    Real.exp (a * ((s : ℝ) - T) ^ 2) * 2 ^ P ≤ ((Elist P q r0).getD s 0 : ℝ) := by
  rw [(specSym.1 P q r0).2 s hs]
  have := specExpRev P q r0 (T + 1) a hr hq ((s - T) + (T - s)) (by omega)
  rwa [absd_sq] at this

set_option maxRecDepth 100000 in
lemma Elist_sym (P q r0 s : ℕ) (hs : s ≤ 2 * T) :
    (Elist P q r0).getD s 0 = (Elist P q r0).getD (2 * T - s) 0 := by
  rw [(specSym.1 P q r0).2 s hs, (specSym.1 P q r0).2 (2 * T - s) (by omega),
    show (2 * T - s - T) + (T - (2 * T - s)) = (s - T) + (T - s) by omega]

set_option maxRecDepth 100000 in
lemma Glist_ge (P qg s0 D : ℕ) (g : ℝ) (hs0 : Real.exp (-g) * 2 ^ P ≤ s0)
    (hq : Real.exp (-(2 * g)) * 2 ^ P ≤ qg) (j : ℕ) (hj : j ≤ 2 * D) :
    Real.exp (-(g * ((j : ℝ) - D) ^ 2)) * 2 ^ P ≤ ((Glist P qg s0 D).getD j 0 : ℝ) := by
  rw [((specSym.2 P qg s0 D).2 j hj).1]
  have := specExpRev P qg s0 (D + 1) (-g) hs0 (by rw [show 2 * -g = -(2 * g) by ring]; exact hq)
    ((j - D) + (D - j)) (by omega)
  rw [absd_sq] at this
  rwa [neg_mul] at this

lemma GD_ge (P qg s0 D : ℕ) (g : ℝ) (hs0 : Real.exp (-g) * 2 ^ P ≤ s0)
    (hq : Real.exp (-(2 * g)) * 2 ^ P ≤ qg) :
    Real.exp (-(g * (D : ℝ) ^ 2)) * 2 ^ P ≤ ((Glist P qg s0 D).headD 0 : ℝ) := by
  rw [((specSym.2 P qg s0 D).2 0 (by omega)).2]
  have := specExpRev P qg s0 (D + 1) (-g) hs0 (by rw [show 2 * -g = -(2 * g) by ring]; exact hq) D
    (by omega)
  rwa [neg_mul] at this

lemma Alist_len (P q r0 : ℕ) : (Alist Nlit P q r0).length = 2 * T + 1 := by
  unfold Alist
  rw [List.length_zipWith, N_len, (specSym.1 P q r0).1]; unfold T; norm_num

lemma Alist_getD (P q r0 s : ℕ) (hs : s < 2 * T + 1) :
    (Alist Nlit P q r0).getD s 0 = Nlit.getD s 0 * (Elist P q r0).getD s 0 := by
  have hN : s < Nlit.length := by rw [N_len]; unfold T at hs; omega
  have hE : s < (Elist P q r0).length := by rw [(specSym.1 P q r0).1]; exact hs
  unfold Alist
  simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_eq_getElem hN,
    List.getElem?_eq_getElem hE, Option.map₂_some_some, Option.getD_some]

lemma Alist_sym (P q r0 s : ℕ) (hs : s ≤ 2 * T) :
    (Alist Nlit P q r0).getD s 0 = (Alist Nlit P q r0).getD (2 * T - s) 0 := by
  rw [Alist_getD _ _ _ _ (by omega), Alist_getD _ _ _ _ (by omega), N_sym s hs, Elist_sym P q r0 s hs]

lemma expo (z t u : ℝ) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    z / (2 * (1 + z)) * ((t / σ) ^ 2 + (u / σ) ^ 2) - z / (2 * (1 - z ^ 2)) * (t / σ - u / σ) ^ 2 =
      z / ((1 + z) * V) * (t ^ 2 + u ^ 2) - z / ((1 - z ^ 2) * V) * (t - u) ^ 2 := by
  have hs := σ_sq
  have hσ := σ_pos
  have hV := V_pos
  have h1 : 1 - z ^ 2 ≠ 0 := by nlinarith
  have h2 : 1 + z ≠ 0 := by linarith
  have e1 : (t / σ) ^ 2 + (u / σ) ^ 2 = (t ^ 2 + u ^ 2) / (V / 2) := by rw [div_pow, div_pow, hs]; ring
  have e2 : (t / σ - u / σ) ^ 2 = (t - u) ^ 2 / (V / 2) := by rw [← sub_div, div_pow, hs]
  rw [e1, e2]
  field_simp

end Moulin.Proof.Renyi.H.Asm
