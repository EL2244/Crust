import Graupel.Proof.GLawGSrcTr
import Graupel.Proof.GLawGSrcW2
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset MvPolynomial

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.Ad

variable {Ω : Type} [Fintype Ω] {ι : Type} [Fintype ι] [DecidableEq ι]

namespace SrcW

lemma memLp_FrKW (A : Alg ι) (W : WickS ι) (ψ : (ι → Bool) → ℝ) (d : ℕ → ℝ) {U : Matrix ι ι ℝ}
    (hU : Uᵀ * U = 1) (r K : ℕ) : MemLp (FrKW ψ d U r K) 2 (gaussian ι) := by
  rw [FrKW_eq A W ψ d U r K hU]; simpa using W.memLp _ 2

theorem GKW_le (A : Alg ι) (W : WickS ι) (ψ : (ι → Bool) → ℝ) (d : ℕ → ℝ) {U : Matrix ι ι ℝ}
    (hd : d 0 = 0) (hU : Uᵀ * U = 1) (K R0 : ℕ) (hR0 : R0 ≤ Fintype.card ι) (β : ℕ → ℝ)
    (hβ0 : ∀ r, 0 ≤ β r) (hβ : ∀ r ∈ Ioc 0 R0, ∀ S : Finset ι, S.card = r → betaS U S K ≤ β r) :
    ∫ y, GKW ψ d U K y ^ 2 ∂(gaussian ι) ≤ Graupel.Rejection.Abstract.average (fun ε => ψ ε ^ 2) *
      (∑ r ∈ Ioc 0 R0, √((Fintype.card ι).choose r * aRK d r K *
          min 1 ((Fintype.card ι).choose r * β r)) +
        √(∑ r ∈ Ioc R0 (Fintype.card ι), (Fintype.card ι).choose r * aRK d r K)) ^ 2 := by
  set v := Graupel.Rejection.Abstract.average (fun ε => ψ ε ^ 2) with hv
  have hv0 : 0 ≤ v := by rw [hv]; unfold Graupel.Rejection.Abstract.average; positivity
  have hsplit : ∀ y, GKW ψ d U K y = ∑ r ∈ Ioc 0 R0, FrKW ψ d U r K y +
      ∑ r ∈ Ioc R0 (Fintype.card ι), FrKW ψ d U r K y := fun y => by
    unfold GKW
    rw [show Icc 1 (Fintype.card ι) = Ioc 0 (Fintype.card ι) by ext r; simp [Nat.lt_iff_add_one_le],
      sum_Ioc_consecutive _ (Nat.zero_le _) hR0]
  have m1 : MemLp (fun y => ∑ r ∈ Ioc 0 R0, FrKW ψ d U r K y) 2 (gaussian ι) :=
    memLp_finsetSum _ fun r _ => memLp_FrKW A W ψ d hU r K
  have m2 : MemLp (fun y => ∑ r ∈ Ioc R0 (Fintype.card ι), FrKW ψ d U r K y) 2 (gaussian ι) :=
    memLp_finsetSum _ fun r _ => memLp_FrKW A W ψ d hU r K
  have h1 : √(∫ y, (∑ r ∈ Ioc 0 R0, FrKW ψ d U r K y) ^ 2 ∂(gaussian ι)) ≤
      √v * ∑ r ∈ Ioc 0 R0, √((Fintype.card ι).choose r * aRK d r K *
        min 1 ((Fintype.card ι).choose r * β r)) := by
    refine (ChaosExp.sqrt_sum_le _ fun r _ => memLp_FrKW A W ψ d hU r K).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun r hr => ?_
    rw [← Real.sqrt_mul hv0]
    exact Real.sqrt_le_sqrt (mainW A W ψ d U r K (β r) hd hU (hβ0 r) (hβ r hr))
  have h2 : √(∫ y, (∑ r ∈ Ioc R0 (Fintype.card ι), FrKW ψ d U r K y) ^ 2 ∂(gaussian ι)) ≤
      √v * √(∑ r ∈ Ioc R0 (Fintype.card ι), (Fintype.card ι).choose r * aRK d r K) := by
    rw [← Real.sqrt_mul hv0]
    exact Real.sqrt_le_sqrt (groupW A W ψ d U _ K hd hU)
  have h3 := (ChaosExp.sqrt_add_le m1 m2).trans (add_le_add h1 h2)
  simp only [← hsplit] at h3
  have hI : 0 ≤ ∫ y, GKW ψ d U K y ^ 2 ∂(gaussian ι) := integral_nonneg fun y => sq_nonneg _
  have hS : 0 ≤ ∑ r ∈ Ioc 0 R0, √((Fintype.card ι).choose r * aRK d r K *
      min 1 ((Fintype.card ι).choose r * β r)) +
      √(∑ r ∈ Ioc R0 (Fintype.card ι), (Fintype.card ι).choose r * aRK d r K) :=
    add_nonneg (sum_nonneg fun r _ => Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc ∫ y, GKW ψ d U K y ^ 2 ∂(gaussian ι) = √(∫ y, GKW ψ d U K y ^ 2 ∂(gaussian ι)) ^ 2 := (Real.sq_sqrt hI).symm
    _ ≤ (√v * (∑ r ∈ Ioc 0 R0, √((Fintype.card ι).choose r * aRK d r K *
          min 1 ((Fintype.card ι).choose r * β r)) +
        √(∑ r ∈ Ioc R0 (Fintype.card ι), (Fintype.card ι).choose r * aRK d r K))) ^ 2 := by
        rw [mul_add]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
    _ = v * _ := by rw [mul_pow, Real.sq_sqrt hv0]

end SrcW

open Mldsa.LawG.Ad.SrcW Mldsa.LawG.Ad.SrcP in
theorem normOK_srcS1 (A : Alg ι) (W : WickS ι) (L : Law Ω) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1)
    {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) (σ : Signs ι) {P : Type} [Fintype P] {nc : NormC P}
    (hN : NormOK (L.F ρ U) (L.d ρ) U nc) (hNA : 0 ≤ nc.NA) {κ v2 ν B : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : ∀ ε, |σ.φ ε - 1| ≤ κ) (hv : Graupel.Rejection.Abstract.average (fun ε => (σ.φ ε - 1) ^ 2) ≤ v2) (b : ℕ → ℝ)
    (hb : ∀ K, ∫ y, GKW (fun ε => σ.φ ε - 1) (L.d ρ) U K y ^ 2 ∂(gaussian ι) ≤
      Graupel.Rejection.Abstract.average (fun ε => (σ.φ ε - 1) ^ 2) * b K)
    (hB : ∀ n, ∑ K ∈ range n, b K ≤ B) (hν0 : 0 ≤ ν) (hν : v2 * B ≤ ν ^ 2) (q0 : ℕ) :
    NormOK ((srcS1 L ρ U σ).F ρ) (L.d ρ) U (transfer nc κ ν q0) := by
  have hρ : ρ ^ 2 < 1 := by nlinarith
  have hB0 : 0 ≤ B := by simpa using hB 0
  have tF : Tame (L.F ρ U) := by
    rw [← srcG_F L hρ hU]; exact PrimP.tame_srcF _ h0 h1
  have tF' : Tame ((srcS1 L ρ U σ).F ρ) := PrimP.tame_srcF _ h0 h1
  refine normOK_transfer hN tF tF' (F_pos L hρ U) hκ0 hν0 hNA (srcS1_rel L hρ hU σ hκ) ?_ q0
  exact (srcS1_l2 A W L h0 h1 hU σ b B hb hB).trans
    ((mul_le_mul_of_nonneg_right hv hB0).trans hν)

end Mldsa.LawG.Ad
