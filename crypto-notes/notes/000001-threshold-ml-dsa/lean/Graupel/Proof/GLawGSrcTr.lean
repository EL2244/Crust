import Graupel.Proof.Rejection.AdPrimA
import Graupel.Proof.Rejection.ChaosExpBase
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.Ad

variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace SrcP

def transfer {P : Type} (nc : NormC P) (κ ν : ℝ) (q0 : ℕ) : NormC (Option P) where
  q o := o.elim q0 nc.q
  N o := o.elim κ fun π => (1 + κ) * nc.N π
  K1 := nc.K1
  n1 := nc.n1
  NA := nc.NA + ν

lemma ratio_bound {F F' : (ι → ℝ) → ℝ} {κ : ℝ} (hpos : ∀ y, 0 < F y)
    (hrel : ∀ y, |F' y - F y| ≤ κ * F y) (y : ι → ℝ) :
    |F' y / F y - 1| ≤ κ ∧ |F' y / F y| ≤ 1 + κ := by
  have hF := hpos y
  have e : F' y / F y - 1 = (F' y - F y) / F y := by field_simp
  have h1 : |F' y / F y - 1| ≤ κ := by
    rw [e, abs_div, abs_of_pos hF, div_le_iff₀ hF]; exact hrel y
  refine ⟨h1, ?_⟩
  calc |F' y / F y| = |(F' y / F y - 1) + 1| := by ring_nf
    _ ≤ |F' y / F y - 1| + |1| := abs_add_le _ _
    _ ≤ 1 + κ := by rw [abs_one]; linarith

lemma tame_ratio {F F' : (ι → ℝ) → ℝ} {κ : ℝ} (hF : Tame F) (hF' : Tame F') (hpos : ∀ y, 0 < F y)
    (hrel : ∀ y, |F' y - F y| ≤ κ * F y) : Tame fun y => F' y / F y :=
  Tame.mk (hF'.meas.div hF.meas) (1 + κ) 0 fun y => by
    simp only [zero_mul, Real.exp_zero, mul_one]; exact (ratio_bound hpos hrel y).2

lemma int_pow_le {G : (ι → ℝ) → ℝ} (hG : Tame G) {M : ℝ} (_hM : 0 ≤ M) (h : ∀ y, |G y| ≤ M) (q : ℕ) :
    ∫ y, G y ^ (2 * q) ∂(gaussian ι) ≤ M ^ (2 * q) := by
  have hi : Integrable (fun _ : ι → ℝ => M ^ (2 * q)) (gaussian ι) := integrable_const _
  calc ∫ y, G y ^ (2 * q) ∂(gaussian ι) ≤ ∫ _y, M ^ (2 * q) ∂(gaussian ι) :=
        integral_mono ((hG.pow _).integrable) hi fun y => by
          rw [← (even_two_mul q).pow_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h y) _
    _ = M ^ (2 * q) := by simp

end SrcP

open Mldsa.LawG.Ad.SrcP in
theorem normOK_transfer {P : Type} [Fintype P] {F F' : (ι → ℝ) → ℝ} {d : ℕ → ℝ}
    {U : Matrix ι ι ℝ} {nc : NormC P} (hN : NormOK F d U nc) (hF : Tame F) (hF' : Tame F')
    (hpos : ∀ y, 0 < F y) {κ ν : ℝ} (hκ : 0 ≤ κ) (hν : 0 ≤ ν) (hNA : 0 ≤ nc.NA)
    (hrel : ∀ y, |F' y - F y| ≤ κ * F y) (hl2 : ∫ y, (F' y - F y) ^ 2 ∂(gaussian ι) ≤ ν ^ 2) (q0 : ℕ) :
    NormOK F' d U (transfer nc κ ν q0) := by
  obtain ⟨⟨G, hGt, hFG, hGN⟩, hn1, hA⟩ := hN
  have hR := tame_ratio hF hF' hpos hrel
  refine ⟨⟨fun o => o.elim (fun y => F' y / F y - 1) fun π y => G π y * (F' y / F y), fun o => ?_,
    fun y => ?_, fun o => ?_⟩, hn1, ?_⟩
  · cases o with
    | none => exact hR.sub (Tame.const 1)
    | some π => exact (hGt π).mul hR
  · have e := hFG y
    have hFy := hpos y
    rw [Fintype.sum_option]
    simp only [Option.elim]
    rw [← Finset.sum_mul, show 1 + (F' y / F y - 1 + (∑ π, G π y) * (F' y / F y)) =
      (1 + ∑ π, G π y) * (F' y / F y) by ring, ← e]
    field_simp
  · cases o with
    | none => exact int_pow_le (hR.sub (Tame.const 1)) hκ (fun y => (ratio_bound hpos hrel y).1) q0
    | some π =>
      simp only [transfer, Option.elim]
      have h1 : ∀ y, (G π y * (F' y / F y)) ^ (2 * nc.q π) ≤
          (1 + κ) ^ (2 * nc.q π) * G π y ^ (2 * nc.q π) := fun y => by
        rw [mul_pow, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ ((even_two_mul _).pow_nonneg _)
        rw [← (even_two_mul _).pow_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (ratio_bound hpos hrel y).2 _
      calc ∫ y, (G π y * (F' y / F y)) ^ (2 * nc.q π) ∂(gaussian ι)
          ≤ ∫ y, (1 + κ) ^ (2 * nc.q π) * G π y ^ (2 * nc.q π) ∂(gaussian ι) :=
            integral_mono (((hGt π).mul hR).pow _).integrable
              (((hGt π).pow _).integrable.const_mul _) h1
        _ = (1 + κ) ^ (2 * nc.q π) * ∫ y, G π y ^ (2 * nc.q π) ∂(gaussian ι) := integral_const_mul _ _
        _ ≤ (1 + κ) ^ (2 * nc.q π) * nc.N π ^ (2 * nc.q π) :=
            mul_le_mul_of_nonneg_left (hGN π) (by positivity)
        _ = ((1 + κ) * nc.N π) ^ (2 * nc.q π) := by rw [mul_pow]
  · simp only [transfer]
    have tS : Tame fun y => ∑ k ∈ nc.K1, FrK d U 1 k y :=
      Tame.sum _ fun k _ => PrimP.tame_FrK d U 1 k
    have ma : MemLp (fun y => F y - 1 - ∑ k ∈ nc.K1, FrK d U 1 k y) 2 (gaussian ι) :=
      ((hF.sub (Tame.const 1)).sub tS).memLp_two
    have mb : MemLp (fun y => F' y - F y) 2 (gaussian ι) := (hF'.sub hF).memLp_two
    have h := ChaosExp.sqrt_add_le ma mb
    have e : ∀ x, F x - 1 - ∑ k ∈ nc.K1, FrK d U 1 k x + (F' x - F x) =
        F' x - 1 - ∑ k ∈ nc.K1, FrK d U 1 k x := fun x => by ring
    simp only [e] at h
    have h2 : √(∫ y, (F y - 1 - ∑ k ∈ nc.K1, FrK d U 1 k y) ^ 2 ∂(gaussian ι)) ≤ nc.NA :=
      Real.sqrt_le_iff.2 ⟨hNA, hA⟩
    have h3 : √(∫ y, (F' y - F y) ^ 2 ∂(gaussian ι)) ≤ ν := Real.sqrt_le_iff.2 ⟨hν, hl2⟩
    have h4 := h.trans (add_le_add h2 h3)
    have h0 : 0 ≤ ∫ y, (F' y - 1 - ∑ k ∈ nc.K1, FrK d U 1 k y) ^ 2 ∂(gaussian ι) :=
      integral_nonneg fun y => sq_nonneg _
    calc ∫ y, (F' y - 1 - ∑ k ∈ nc.K1, FrK d U 1 k y) ^ 2 ∂(gaussian ι)
        = √(∫ y, (F' y - 1 - ∑ k ∈ nc.K1, FrK d U 1 k y) ^ 2 ∂(gaussian ι)) ^ 2 := (Real.sq_sqrt h0).symm
      _ ≤ (nc.NA + ν) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h4 2

end Mldsa.LawG.Ad
