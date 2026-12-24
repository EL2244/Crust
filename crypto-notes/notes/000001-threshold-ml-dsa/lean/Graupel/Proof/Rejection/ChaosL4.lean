import Graupel.Proof.Rejection.ChaosL4One
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset MvPolynomial
open scoped ENNReal NNReal Nat

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Mldsa.LawG.L4P

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma nrm_nonneg {α : Type} [MeasurableSpace α] (μ : Measure α) (p : ℝ) (g : α → ℝ) :
    0 ≤ nrm μ p g :=
  Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _

lemma nrm_eq {α : Type} [MeasurableSpace α] (μ : Measure α) (p : ℕ) (hp : 1 ≤ p) (g : α → ℝ)
    (hg : MemLp g (p : ℝ≥0) μ) : nrm μ p g = (eLpNorm g (p : ℝ≥0) μ).toReal := by
  have h0 : ((p : ℝ≥0) : ℝ≥0∞) ≠ 0 := by
    simp only [ne_eq, ENNReal.coe_eq_zero, Nat.cast_eq_zero]; omega
  rw [hg.eLpNorm_eq_integral_rpow_norm h0 ENNReal.coe_ne_top, ENNReal.toReal_ofReal (by positivity)]
  simp [nrm, one_div]

lemma nrm_sum_le {α κ : Type} [MeasurableSpace α] (μ : Measure α) (p : ℕ) (hp : 1 ≤ p)
    (s : Finset κ) (f : κ → α → ℝ) (hf : ∀ i ∈ s, MemLp (f i) (p : ℝ≥0) μ) :
    nrm μ p (fun y => ∑ i ∈ s, f i y) ≤ ∑ i ∈ s, nrm μ p (f i) := by
  have e : (fun y => ∑ i ∈ s, f i y) = ∑ i ∈ s, f i := by funext y; simp
  have hs : MemLp (∑ i ∈ s, f i) (p : ℝ≥0) μ := memLp_finsetSum' s hf
  have h1 : (1 : ℝ≥0∞) ≤ ((p : ℝ≥0) : ℝ≥0∞) := by exact_mod_cast hp
  rw [e, nrm_eq μ p hp _ hs, sum_congr rfl fun i hi => nrm_eq μ p hp _ (hf i hi),
    ← ENNReal.toReal_sum fun i hi => (hf i hi).ne]
  exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun i hi => (hf i hi).ne)
    (eLpNorm_sum_le h1)

lemma FrK_split (d : ℕ → ℝ) (U : Matrix ι ι ℝ) (r K : ℕ) :
    FrK d U r K = fun y => ∑ S ∈ powersetCard r (univ : Finset ι), Pi (rot U (chaos S K (dS d S))) y := by
  funext y
  simp only [FrK, Pi, rot, Graupel.Rejection.Abstract.average]
  rw [Finset.sum_comm, Finset.sum_div]

theorem main (hA : Alg ι) (hW : WickS ι) (hL : L2S ι) (d : ℕ → ℝ) (U : Matrix ι ι ℝ)
    (r J p M : ℕ) (k2 β E : ℕ → ℝ) (hU : Flat U) (hr : 1 ≤ r) (hp : 1 ≤ p) (hJM : J ≤ M)
    (hk0 : k2 0 = 1) (hk : ∀ m, 0 ≤ k2 m) (hEB : EvenBound ι p k2 M)
    (hβ : ∀ S : Finset ι, S.card = r → ∀ j, j ≤ J → betaS U S (2 * j) ≤ β (2 * j))
    (hE : ExpDom ((Fintype.card ι : ℝ) / r) k2 E J) :
    nrm (gaussian ι) p (FrK d U r (2 * J)) ≤
      (Fintype.card ι).choose r * √(aRK d r (2 * J) * B4 ((r : ℝ) / Fintype.card ι) k2 β E J) := by
  have hmem : ∀ S ∈ powersetCard r (univ : Finset ι),
      MemLp (Pi (rot U (chaos S (2 * J) (dS d S)))) (p : ℝ≥0) (gaussian ι) := by
    intro S _
    rw [← hW.cp S (2 * J) (dS d S), hW.pi_rot U _ hU.orth]
    exact hW.memLp _ _
  have hone : ∀ S ∈ powersetCard r (univ : Finset ι),
      nrm (gaussian ι) p (Pi (rot U (chaos S (2 * J) (dS d S)))) ≤
        √(aRK d r (2 * J) * B4 ((r : ℝ) / Fintype.card ι) k2 β E J) := by
    intro S hS
    have hc : S.card = r := (Finset.mem_powersetCard.mp hS).2
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    have h1 := one hA hW hL U S J p M k2 β E (dS d S) hU hne hJM hk0 hk hEB (hβ S hc)
      (by rw [hc]; exact hE)
    rw [hL.nsq_dS, hc] at h1
    rw [← Real.sqrt_sq (nrm_nonneg _ _ _)]
    exact Real.sqrt_le_sqrt h1
  rw [FrK_split]
  refine (nrm_sum_le _ p hp _ _ hmem).trans ?_
  refine (Finset.sum_le_sum hone).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]

theorem nelson (hA : Alg ι) (hW : WickS ι) (hL : L2S ι) (d : ℕ → ℝ) (U : Matrix ι ι ℝ)
    (R : Finset ℕ) (K p : ℕ) (hU : Uᵀ * U = 1) (hN : NelsonB ι p) :
    nrm (gaussian ι) p (fun y => ∑ r ∈ R, FrK d U r K y) ^ 2 ≤
      ((p : ℝ) - 1) ^ K * ∫ y, (∑ r ∈ R, FrK d U r K y) ^ 2 ∂(gaussian ι) := by
  set P' := ∑ r ∈ R, FP d U r K with hP'
  have hh : P'.IsHomogeneous K := IsHomogeneous.sum _ _ _ fun r _ => hL.FP_hom d U r K
  have hon : On univ P' := fun m _ i hi => absurd (mem_univ i) hi
  have e1 : (fun y => ∑ r ∈ R, FrK d U r K y) = wick P' := by
    funext y
    rw [hP', hW.sum]
    exact Finset.sum_congr rfl fun r _ => by rw [hL.FrK_eq d U r K hU]
  have e2 : wick P' = chaos univ K (oc P') := by
    rw [← hW.cp univ K (oc P'), hA.cp_oc univ K P' hon hh]
  have e3 : nsq univ K (oc P') = ∫ y, (∑ r ∈ R, FrK d U r K y) ^ 2 ∂(gaussian ι) := by
    have h4 := hA.fis_cp univ univ K (oc P') (oc P')
    rw [Finset.inter_self, hA.cp_oc univ K P' hon hh, ← hW.inner] at h4
    have e1' : ∀ y, ∑ r ∈ R, FrK d U r K y = wick P' y := fun y => congrFun e1 y
    simp only [nsq, e1', sq]
    exact h4.symm
  rw [e1, e2, ← e3]
  exact hN K (oc P')

theorem odd (hA : Alg ι) (hL : L2S ι) (d : ℕ → ℝ) (U : Matrix ι ι ℝ) (r K : ℕ)
    (hU : Uᵀ * U = 1) (hK : Odd K) : FrK d U r K = 0 := by
  have hFP : FP d U r K = 0 := by
    ext m
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_contra h
    have hdeg := hL.FP_hom d U r K h
    rw [FP, hA.coeff_piP] at h
    split_ifs at h with hall
    · rw [deg_eq] at hdeg
      have : Even (∑ i, m i) := Finset.even_sum _ fun i _ => hall i
      rw [hdeg] at this
      exact (Nat.not_even_iff_odd.mpr hK) this
    · exact h rfl
  rw [hL.FrK_eq d U r K hU, hFP]
  funext x
  simp [wick]

end Mldsa.LawG.L4P

namespace Mldsa.LawG

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem l4S (hA : Alg ι) (hW : WickS ι) (hL : L2S ι) : L4S ι where
  one U S J p M k2 β E a hU hS hJM hk0 hk hEB hβ hE :=
    L4P.one hA hW hL U S J p M k2 β E a hU hS hJM hk0 hk hEB hβ hE
  main d U r J p M k2 β E hU hr hp hJM hk0 hk hEB hβ hE :=
    L4P.main hA hW hL d U r J p M k2 β E hU hr hp hJM hk0 hk hEB hβ hE
  nelson d U R K p hU hN := L4P.nelson hA hW hL d U R K p hU hN
  odd d U r K hU hK := L4P.odd hA hL d U r K hU hK

end Mldsa.LawG
