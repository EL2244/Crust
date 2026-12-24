import MoulinTracked.Proof.Lines35.Hasse
import MoulinTracked.Proof.Lines35.SharpTop
import MoulinTracked.Proof.Lines35.Short
import MoulinTracked.Proof.Lines35.TightCls
import MoulinTracked.Proof.Lines35.TightFour
open MoulinTracked.Proof.Signs35.Names

open MeasureTheory Matrix Finset
open scoped BigOperators Classical

set_option maxRecDepth 100000
set_option linter.constructorNameAsVariable false

namespace MoulinTracked.Proof.Lines35.Tight

open Moulin.Proof.Renyi MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names MoulinTracked.Proof.Signs35.Names.Tab MoulinTracked.Proof.Lines35.Sharp

def xL : List (ℕ × ℕ) := [(794819, 88), (1445103, 90), (1924169, 92)]
def tL : List (ℕ × ℕ) := [(13799, 82), (1685649, 90), (1415073, 91)]
def gT (K : ℕ) : ℚ := if K ≤ 8 then at1 tL ((K - 4) / 2) else gS K

def xT (J : ℕ) : ℚ := cycT fun s0 s1 s2 s3 => mx J s0 s1 s2 s3 * c4' (2 * J) s0 s1 s2 s3

lemma c_x : ∀ i < 3, xT (i + 2) ≤ at1 xL i := by decide +kernel
lemma c_g : ∀ i < 3, at1 xL i / muS 0 + gr zt (2 * (i + 2)) < at1 tL i := by decide +kernel

variable {U : Matrix (Fin PRO.H) (Fin PRO.H) ℝ} {ρ : ℝ}

theorem G0_sum (hU : Flat U) (hF : Fo U) (hρ : ρ ^ 2 = 24 / 25) {J : ℕ} (hJ : J ≤ 25) :
    ∑ S ∈ univ.filter (fun S : Names.Sub (Fin PRO.H) 93 => EvenS PRO.lines S ∧ (inc S).card = 8),
      nrm (γ (Fin PRO.H)) (2 : ℕ) (G0 PRO.lines U ρ S (2 * J)) ^ 2 ≤ xT J := by
  simp only [xT, ← c4_eq]
  refine cycT_sum (fun S => nrm (γ (Fin PRO.H)) (2 : ℕ) (G0 PRO.lines U ρ S (2 * J)) ^ 2)
    (fun S h => G0_odd hU hρ (by omega) h) _ (fun _ _ _ _ => mul_nonneg (mx0 _ _ _ _ _) (c40 _ _ _ _ _)) fun t S r => ?_
  refine (G0_mx hU hF hρ r (by omega)).trans ((mul_le_mul_of_nonneg_left (wS_reads hρ (by omega) r)
    (by exact_mod_cast mx0 _ _ _ _ _)).trans (le_of_eq ?_))
  push_cast; ring

theorem gamma_tight (hU : Flat U) (hF : Fo U) (hρ : ρ ^ 2 = 24 / 25) {i : ℕ} (hi : i < 3) :
    ∑ A, (PRO.lines.psrc U ρ).u A * ∫ y, wick (projK ((PRO.lines.psrc U ρ).S A) ρ (2 * (i + 2)) -
      projK (PRO.lines.srcInd U ρ) ρ (2 * (i + 2))) y ^ 2 ∂(γ (Fin PRO.H)) < at1 tL i :=
  (gamma_gen hU hρ (i + 2) (by omega) zt (fun _ hh _ _ hL => zt_le hρ (by omega) hL) (X := at1 xL i)
    ((G0_sum hU hF hρ (by omega)).trans (by exact_mod_cast c_x i hi))).trans_lt (by exact_mod_cast c_g i hi)

lemma fo_V : Fo V where
  card := by rw [Fintype.card_fin]; norm_num
  four i j k l h1 h2 h3 h4 h5 h6 := by
    have e : ∀ c, V c i * V c j * (V c k * V c l) =
        ((Lines35.U c i * Lines35.U c j * Lines35.U c k * Lines35.U c l : ℤ) : ℝ) / 675840 ^ 2 := fun c => by
      have : √(H : ℝ) * √(H : ℝ) = 675840 := by rw [Real.mul_self_sqrt (by positivity)]; norm_num
      simp only [V, div_mul_div_comm, this]
      push_cast; ring
    have h' : |((∑ c, Lines35.U c i * Lines35.U c j * Lines35.U c k * Lines35.U c l : ℤ) : ℝ)| ≤ 1650 := by
      exact_mod_cast fourColumns i j k l h1 h2 h3 h4 h5 h6
    rw [sum_congr rfl fun c _ => e c, ← sum_div, ← Int.cast_sum, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 675840 ^ 2)]
    exact div_le_div_of_nonneg_right h' (by positivity)

end MoulinTracked.Proof.Lines35.Tight

namespace MoulinTracked.Proof.Lines35

open MeasureTheory Moulin.Proof.Renyi MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35

theorem lowDeg_tight {K : ℕ} (hK : K ∈ T2) : rho ^ (2 * K) * moment 2 (lowDeg K) < Tight.gT K := by
  unfold Tight.gT
  split_ifs with h8
  · obtain ⟨i, hi, rfl⟩ := mem_image.1 hK
    have h : ∑ A, law.u A * ∫ y, wick (projK (law.S A) rho (2 * (i + 2)) -
        projK (lines.srcInd V rho) rho (2 * (i + 2))) y ^ 2 ∂(γ (Fin H)) < Tab.at1 Tight.tL i := by
      rw [law_eq, lines_eq]
      exact Tight.gamma_tight (U := V) (ρ := rho) V_flat Tight.fo_V rho_sq (by omega)
    rw [show 2 * (i + 2) = 2 * i + 4 by ring] at h
    rw [show (2 * i + 4 - 4) / 2 = i by omega]
    refine lt_of_eq_of_lt ?_ h
    have e := fun A y => gamma_deg A (2 * i + 4) y
    simp only [ind] at e
    simp only [e, mul_pow, integral_const_mul, moment, mul_sum, ← pow_mul, mul_comm (2 * i + 4) 2]
    exact sum_congr rfl fun A _ => by ring
  · exact lowDeg_lt hK

lemma second_tight {nb : ℕ → ℚ} (c : ∀ K ∈ T2, Tight.gT K + Zero.zN K ^ 2 ≤ nb K) :
    ∀ K ∈ T2, moment 2 (fun A => wick (p2 A K)) < nb K := fun K hK => by
  have hK1 : 1 ≤ K := by rw [T2_eq] at hK; have := (Finset.mem_Icc.1 (Finset.mem_filter.1 hK).1).1; omega
  have e := rc (c K hK)
  have z := zero_le hK
  rw [second_moment hK1]
  push_cast at e z
  linarith [lowDeg_tight hK]

end MoulinTracked.Proof.Lines35
