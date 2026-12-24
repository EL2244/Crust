import MoulinTracked.Proof.Lines18.Expand
import MoulinTracked.Proof.Lines18.SharpChkA
import MoulinTracked.Proof.Lines18.SharpChkB
import MoulinTracked.Proof.Lines18.SharpChkC

open MeasureTheory Matrix Finset
open scoped BigOperators Classical

set_option linter.constructorNameAsVariable false

namespace MoulinTracked.Proof.Lines18.Sharp

open Moulin.Proof.Renyi MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs.Names MoulinTracked.Proof.Signs.Names.Tab MoulinTracked.Proof.Chaos.OG

variable {U : Matrix (Fin BIG.H) (Fin BIG.H) ℝ} {ρ : ℝ}

lemma zt_le (hρ : ρ ^ 2 = 165 / 166) {h L : ℕ} (hh : h ≤ 26) (hL : L ≤ 2 * h) :
    Zd BIG.lines ρ (2 * L) (2 * h) ≤ zt h L := by
  unfold zt
  split_ifs with c
  · obtain ⟨i, rfl⟩ : ∃ i, h = i + 3 := ⟨h - 3, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, L = j + 5 := ⟨L - 5, by omega⟩
    refine (Zd_plain hρ (by omega) (z := 1 / 2 ^ zeL.getD (2 * i + j) 0) (by positivity) (by omega) (by omega)).trans ?_
    rw [Nat.add_sub_cancel, Nat.add_sub_cancel]
    exact_mod_cast c_zp i (by omega) j (by omega)
  · have := Zd_tab hρ h (by omega) hL
    push_cast; exact this

lemma xq_le (hU : Flat U) (hρ : ρ ^ 2 = 165 / 166) {J : ℕ} (h2 : 2 ≤ J) (hJ : J ≤ 26) :
    ∑ S ∈ univ.filter (fun S : Names.Sub (Fin BIG.H) 97 => EvenS BIG.lines S ∧ (inc S).card = 8),
      nrm (γ (Fin BIG.H)) (2 : ℕ) (G0 BIG.lines U ρ S (2 * J)) ^ 2 ≤ xq J := by
  by_cases h5 : J ≤ 5
  · refine (G0_sum hU hρ (by omega)).trans ?_
    rw [xL_eq]
    interval_cases J
    exacts [mod_cast c_x2, mod_cast c_x3, mod_cast c_x4, mod_cast c_x5]
  · rw [xq, if_neg h5]
    push_cast
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (zt_le hρ hJ (L := 4) (by omega)) (bo0 _ _))
    rw [Zd, mul_sum]
    refine sum_le_sum fun S hS => ?_
    rw [mem_filter] at hS
    have h8 : (inc S).card = 8 := hS.2.2
    have hne : (lns S ∪ ∅).Nonempty := by
      rw [union_empty, nonempty_iff_ne_empty]
      intro e
      rw [card_inc, e, sum_empty] at h8
      omega
    refine (oneLe_bo hU J _ _ hne).trans ((mul_le_mul_of_nonneg_right (nsq_G0 hρ (by omega) S) (bo0 _ _)).trans ?_)
    by_cases h0 : wS BIG.lines ρ S (2 * J) = 0
    · rw [h0, zero_mul, mul_zero]
    · have := (wS_ne _ ρ h0).1
      rw [mul_comm, union_empty]
      exact mul_le_mul_of_nonneg_right (bo_mono _ (by omega)) (wS_nonneg _ _ _ _)

lemma c_g {J : ℕ} (h2 : 2 ≤ J) (hJ : J ≤ 26) : xq J / muS 0 + gr zt (2 * J) < gS (2 * J) := by
  interval_cases J
  exacts [c_g2, c_g3, c_g4, c_g5, c_g6, c_g7, c_g8, c_g9, c_g10, c_g11, c_g12, c_g13, c_g14, c_g15, c_g16, c_g17, c_g18, c_g19, c_g20, c_g21, c_g22, c_g23, c_g24, c_g25, c_g26]

theorem gamma_sharp (hU : Flat U) (hρ : ρ ^ 2 = 165 / 166) {J : ℕ} (h2 : 2 ≤ J) (hJ : J ≤ 26) :
    ∑ A, (BIG.lines.psrc U ρ).u A * ∫ y, wick (projK ((BIG.lines.psrc U ρ).S A) ρ (2 * J) -
      projK (BIG.lines.srcInd U ρ) ρ (2 * J)) y ^ 2 ∂(γ (Fin BIG.H)) < gS (2 * J) :=
  (gamma_gen hU hρ J hJ zt (fun _ hh _ _ hL => zt_le hρ (hh.trans hJ) hL) (xq_le hU hρ h2 hJ)).trans_lt
    (by exact_mod_cast c_g h2 hJ)

end MoulinTracked.Proof.Lines18.Sharp

namespace MoulinTracked.Proof.Lines18

open MeasureTheory Moulin.Proof.Renyi MoulinTracked.Proof.Signs MoulinTracked.Proof.Chaos.OG

theorem lowDeg_lt {K : ℕ} (hK : K ∈ T2) : rho ^ (2 * K) * moment 2 (lowDeg K) < Sharp.gS K := by
  obtain ⟨i, hi, rfl⟩ := mem_image.1 hK
  have hi' := mem_range.1 hi
  have h : ∑ A, law.u A * ∫ y, wick (projK (law.S A) rho (2 * (i + 2)) - projK (lines.srcInd V rho) rho (2 * (i + 2))) y ^ 2
      ∂(γ (Fin H)) < Sharp.gS (2 * (i + 2)) := by
    rw [law_eq, lines_eq]
    exact Sharp.gamma_sharp (U := V) (ρ := rho) V_flat rho_sq (J := i + 2) (by omega) (by omega)
  rw [show 2 * (i + 2) = 2 * i + 4 by ring] at h
  refine lt_of_eq_of_lt ?_ h
  have e := fun A y => gamma_deg A (2 * i + 4) y
  simp only [ind] at e
  simp only [e, mul_pow, integral_const_mul, moment, mul_sum, ← pow_mul, mul_comm (2 * i + 4) 2]
  exact sum_congr rfl fun A _ => by ring

end MoulinTracked.Proof.Lines18
