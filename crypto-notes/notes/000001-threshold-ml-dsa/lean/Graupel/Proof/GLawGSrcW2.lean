import Graupel.Proof.GLawGSrcW1
import Graupel.Proof.Rejection.AsmPieces
import Graupel.Proof.Rejection.ChaosExpPars
import Graupel.Proof.Rejection.ChaosL2Main
import Graupel.Proof.Rejection.KhinS2
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset MvPolynomial Filter Topology

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.Ad

variable {Ω : Type} [Fintype Ω] {ι : Type} [Fintype ι] [DecidableEq ι]

namespace SrcW

open Mldsa.LawG.L2P

lemma piPW_sum (ψ : (ι → Bool) → ℝ) {α : Type} (s : Finset α) (f : α → MP ι) :
    piPW ψ (∑ a ∈ s, f a) = ∑ a ∈ s, piPW ψ (f a) := by
  unfold piPW
  simp only [map_sum, smul_sum]
  rw [sum_comm]

lemma smul_hom {p : MP ι} {K : ℕ} (hp : p.IsHomogeneous K) (c : ℝ) : (c • p).IsHomogeneous K := by
  rw [MvPolynomial.smul_eq_C_mul]; exact hp.C_mul c

lemma piPW_hom (A : Alg ι) (ψ : (ι → Bool) → ℝ) (K : ℕ) (p : MP ι) (hp : p.IsHomogeneous K) :
    (piPW ψ p).IsHomogeneous K := by
  unfold piPW
  exact smul_hom (IsHomogeneous.sum _ _ K fun ε _ => smul_hom (A.lin_hom _ K p hp) _) _

lemma Y_hom (A : Alg ι) (d : ℕ → ℝ) (r K : ℕ) :
    (∑ S ∈ powersetCard r (univ : Finset ι), cp S K (dS d S)).IsHomogeneous K :=
  IsHomogeneous.sum _ _ K fun S _ => A.cp_hom S K (dS d S)

theorem FrKW_eq (A : Alg ι) (W : WickS ι) (ψ : (ι → Bool) → ℝ) (d : ℕ → ℝ) (U : Matrix ι ι ℝ)
    (r K : ℕ) (hU : Uᵀ * U = 1) :
    FrKW ψ d U r K = wick (piPW ψ (lin Uᵀ (∑ S ∈ powersetCard r (univ : Finset ι), cp S K (dS d S)))) := by
  have hf : (fun x => ∑ S ∈ powersetCard r (univ : Finset ι), chaos S K (dS d S) x) =
      wick (∑ S ∈ powersetCard r (univ : Finset ι), cp S K (dS d S)) := by
    funext x
    rw [W.sum]
    exact sum_congr rfl fun S _ => by rw [W.cp]
  unfold FrKW
  rw [hf, wick_piW A W ψ U _ hU]

theorem mainW (A : Alg ι) (W : WickS ι) (ψ : (ι → Bool) → ℝ) (d : ℕ → ℝ) (U : Matrix ι ι ℝ)
    (r K : ℕ) (β : ℝ) (hd : d 0 = 0) (hU : Uᵀ * U = 1) (hβ : 0 ≤ β)
    (hb : ∀ S : Finset ι, S.card = r → betaS U S K ≤ β) :
    ∫ y, FrKW ψ d U r K y ^ 2 ∂(gaussian ι) ≤ Graupel.Rejection.Abstract.average (fun ε => ψ ε ^ 2) *
      ((Fintype.card ι).choose r * aRK d r K * min 1 ((Fintype.card ι).choose r * β)) := by
  have hI : ∫ y, FrKW ψ d U r K y ^ 2 ∂(gaussian ι) =
      fis (piPW ψ (lin Uᵀ (∑ S ∈ powersetCard r (univ : Finset ι), cp S K (dS d S))))
        (piPW ψ (lin Uᵀ (∑ S ∈ powersetCard r (univ : Finset ι), cp S K (dS d S)))) := by
    rw [FrKW_eq A W ψ d U r K hU]
    simp_rw [pow_two]
    exact W.inner _ _
  rw [hI]
  have ha : 0 ≤ aRK d r K := sum_nonneg fun m _ => prod_nonneg fun i _ => sq_nonneg _
  have hC : (0 : ℝ) ≤ (Fintype.card ι).choose r := Nat.cast_nonneg _
  have hv : 0 ≤ Graupel.Rejection.Abstract.average (fun ε => ψ ε ^ 2) := by unfold Graupel.Rejection.Abstract.average; positivity
  rw [mul_min_of_nonneg _ _ (mul_nonneg hC ha), mul_one, mul_min_of_nonneg _ _ hv]
  refine le_min ?_ ?_
  · have h := contractW A ψ U hU K _ (Y_hom A d r K)
    rw [Y_self A d hd r K] at h
    exact h
  · rw [map_sum, piPW_sum]
    refine (tri A _ _).trans ?_
    have hS : ∀ S ∈ powersetCard r (univ : Finset ι),
        √(fis (piPW ψ (lin Uᵀ (cp S K (dS d S)))) (piPW ψ (lin Uᵀ (cp S K (dS d S))))) ≤
          √(Graupel.Rejection.Abstract.average (fun ε => ψ ε ^ 2) * (aRK d r K * β)) := by
      intro S hS
      apply Real.sqrt_le_sqrt
      have h1 := polyW A ψ U S K (cp S K (dS d S)) (A.cp_on S K _) (A.cp_hom S K _)
      rw [cp_self A d K S, (mem_powersetCard.1 hS).2] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hb S (mem_powersetCard.1 hS).2) ha) hv)
    refine (pow_le_pow_left₀ (sum_nonneg fun _ _ => Real.sqrt_nonneg _) (sum_le_sum hS) 2).trans
      (le_of_eq ?_)
    rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul, mul_pow,
      Real.sq_sqrt (mul_nonneg hv (mul_nonneg ha hβ))]
    ring

theorem groupW (A : Alg ι) (W : WickS ι) (ψ : (ι → Bool) → ℝ) (d : ℕ → ℝ) (U : Matrix ι ι ℝ)
    (R : Finset ℕ) (K : ℕ) (hd : d 0 = 0) (hU : Uᵀ * U = 1) :
    ∫ y, (∑ r ∈ R, FrKW ψ d U r K y) ^ 2 ∂(gaussian ι) ≤
      Graupel.Rejection.Abstract.average (fun ε => ψ ε ^ 2) * ∑ r ∈ R, (Fintype.card ι).choose r * aRK d r K := by
  have hF : ∀ y, ∑ r ∈ R, FrKW ψ d U r K y = wick (piPW ψ (lin Uᵀ
      (∑ r ∈ R, ∑ S ∈ powersetCard r (univ : Finset ι), cp S K (dS d S)))) y := by
    intro y
    rw [map_sum, piPW_sum, W.sum]
    exact sum_congr rfl fun r _ => by rw [FrKW_eq A W ψ d U r K hU]
  have hI : ∫ y, (∑ r ∈ R, FrKW ψ d U r K y) ^ 2 ∂(gaussian ι) =
      fis (piPW ψ (lin Uᵀ (∑ r ∈ R, ∑ S ∈ powersetCard r (univ : Finset ι), cp S K (dS d S))))
        (piPW ψ (lin Uᵀ (∑ r ∈ R, ∑ S ∈ powersetCard r (univ : Finset ι), cp S K (dS d S)))) := by
    simp_rw [hF, pow_two]
    exact W.inner _ _
  rw [hI]
  refine (contractW A ψ U hU K _ (IsHomogeneous.sum _ _ K fun r _ => Y_hom A d r K)).trans
    (le_of_eq ?_)
  rw [pyth A _ _ fun r _ r' _ h => Y_orth A d hd K r r' h]
  congr 1
  exact sum_congr rfl fun r _ => Y_self A d hd r K

theorem orthW (A : Alg ι) (W : WickS ι) (ψ : (ι → Bool) → ℝ) (d : ℕ → ℝ) (U : Matrix ι ι ℝ)
    (K K' : ℕ) (hU : Uᵀ * U = 1) (hK : K ≠ K') :
    ∫ y, GKW ψ d U K y * GKW ψ d U K' y ∂(gaussian ι) = 0 := by
  have hG : ∀ K, GKW ψ d U K = wick (∑ r ∈ Icc 1 (Fintype.card ι), piPW ψ (lin Uᵀ
      (∑ S ∈ powersetCard r (univ : Finset ι), cp S K (dS d S)))) := fun K => by
    funext y
    rw [W.sum]
    exact sum_congr rfl fun r _ => by rw [FrKW_eq A W ψ d U r K hU]
  rw [hG K, hG K', W.inner]
  exact A.orth_deg K K' _ _
    (IsHomogeneous.sum _ _ K fun r _ => piPW_hom A ψ K _ (A.lin_hom _ K _ (Y_hom A d r K)))
    (IsHomogeneous.sum _ _ K' fun r _ => piPW_hom A ψ K' _ (A.lin_hom _ K' _ (Y_hom A d r K'))) hK

lemma memLp_GKW (A : Alg ι) (W : WickS ι) (ψ : (ι → Bool) → ℝ) (d : ℕ → ℝ) {U : Matrix ι ι ℝ}
    (hU : Uᵀ * U = 1) (K : ℕ) : MemLp (GKW ψ d U K) 2 (gaussian ι) := by
  unfold GKW
  refine memLp_finsetSum _ fun r _ => ?_
  rw [FrKW_eq A W ψ d U r K hU]
  simpa using W.memLp _ 2

lemma integral_sum_GKW_sq (A : Alg ι) (W : WickS ι) (ψ : (ι → Bool) → ℝ) (d : ℕ → ℝ)
    {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) (n : ℕ) :
    ∫ y, (∑ K ∈ range n, GKW ψ d U K y) ^ 2 ∂(gaussian ι) = ∑ K ∈ range n, ∫ y, GKW ψ d U K y ^ 2 ∂(gaussian ι) := by
  have hm := memLp_GKW A W ψ d hU
  have hi : ∀ K K', Integrable (fun y => GKW ψ d U K y * GKW ψ d U K' y) (gaussian ι) :=
    fun K K' => (hm K).integrable_mul (hm K')
  simp_rw [pow_two, sum_mul, mul_sum]
  rw [integral_finsetSum _ fun K _ => integrable_finsetSum _ fun K' _ => hi K K']
  refine sum_congr rfl fun K _ => ?_
  rw [integral_finsetSum _ fun K' _ => hi K K', sum_eq_single K]
  · intro K' _ h; exact orthW A W ψ d U K K' hU fun e => h e.symm
  · intro h; exact absurd (mem_range.2 (mem_range.1 ‹_›)) h

theorem jensenW (ψ : (ι → Bool) → ℝ) {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) {h : (ι → ℝ) → ℝ}
    (hh : MemLp h 2 (gaussian ι)) :
    ∫ y, PiW ψ (rot U h) y ^ 2 ∂(gaussian ι) ≤ Graupel.Rejection.Abstract.average (fun ε => ψ ε ^ 2) * ∫ x, h x ^ 2 ∂(gaussian ι) := by
  have hmix : ∀ ε, MeasurePreserving (S2.mix U ε) (gaussian ι) (gaussian ι) := fun ε => S2.mix_inv hU ε
  have hsq : Integrable (fun x => h x ^ 2) (gaussian ι) := hh.integrable_sq
  have hint : ∀ ε, Integrable (fun y => h (Uᵀ *ᵥ Graupel.Rejection.Abstract.flip ε y) ^ 2) (gaussian ι) := fun ε =>
    (hmix ε).integrable_comp_of_integrable hsq
  have pt : ∀ y, PiW ψ (rot U h) y ^ 2 ≤
      Graupel.Rejection.Abstract.average (fun ε => ψ ε ^ 2) * Graupel.Rejection.Abstract.average (fun ε => h (Uᵀ *ᵥ Graupel.Rejection.Abstract.flip ε y) ^ 2) := fun y => by
    unfold PiW rot Graupel.Rejection.Abstract.average
    have cs := Finset.sum_mul_sq_le_sq_mul_sq univ ψ fun ε => h (Uᵀ *ᵥ Graupel.Rejection.Abstract.flip ε y)
    rw [div_pow, div_mul_div_comm, ← pow_two]
    exact div_le_div_of_nonneg_right cs (by positivity)
  have hR : Integrable (fun y => Graupel.Rejection.Abstract.average (fun ε => ψ ε ^ 2) * Graupel.Rejection.Abstract.average (fun ε => h (Uᵀ *ᵥ Graupel.Rejection.Abstract.flip ε y) ^ 2))
      (gaussian ι) := by
    unfold Graupel.Rejection.Abstract.average
    exact ((integrable_finsetSum _ fun ε _ => hint ε).div_const _).const_mul _
  refine (integral_mono_of_nonneg (Eventually.of_forall fun y => sq_nonneg _) hR
    (Eventually.of_forall pt)).trans (le_of_eq ?_)
  rw [integral_const_mul]
  congr 1
  unfold Graupel.Rejection.Abstract.average
  rw [integral_div, integral_finsetSum _ fun ε _ => hint ε]
  have : ∀ ε, ∫ y, h (Uᵀ *ᵥ Graupel.Rejection.Abstract.flip ε y) ^ 2 ∂(gaussian ι) = ∫ x, h x ^ 2 ∂(gaussian ι) := fun ε => by
    have e := integral_map (μ := gaussian ι) (φ := S2.mix U ε) (f := fun x => h x ^ 2)
      (hmix ε).measurable.aemeasurable (by rw [(hmix ε).map_eq]; exact hsq.aestronglyMeasurable)
    rw [(hmix ε).map_eq] at e
    exact e.symm
  simp only [this, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
  push_cast; field_simp

lemma PiW_lin (ψ : (ι → Bool) → ℝ) (U : Matrix ι ι ℝ) (f : (ι → ℝ) → ℝ) (n : ℕ)
    (g : ℕ → (ι → ℝ) → ℝ) (y : ι → ℝ) :
    PiW ψ (rot U fun x => f x - 1 - ∑ K ∈ range n, g K x) y =
      PiW ψ (rot U f) y - Graupel.Rejection.Abstract.average ψ - ∑ K ∈ range n, PiW ψ (rot U (g K)) y := by
  unfold PiW rot Graupel.Rejection.Abstract.average
  simp only [mul_sub, mul_one, sum_sub_distrib, mul_sum, sub_div, sum_div]
  rw [sum_comm]

end SrcW

open Mldsa.LawG.Ad.SrcW in
theorem srcS1_l2 (A : Alg ι) (W : WickS ι) (L : Law Ω) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1)
    {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1) (σ : Signs ι) (b : ℕ → ℝ) (B : ℝ)
    (hb : ∀ K, ∫ y, GKW (fun ε => σ.φ ε - 1) (L.d ρ) U K y ^ 2 ∂(gaussian ι) ≤
      Graupel.Rejection.Abstract.average (fun ε => (σ.φ ε - 1) ^ 2) * b K)
    (hB : ∀ n, ∑ K ∈ range n, b K ≤ B) :
    ∫ y, ((srcS1 L ρ U σ).F ρ y - L.F ρ U y) ^ 2 ∂(gaussian ι) ≤ Graupel.Rejection.Abstract.average (fun ε => (σ.φ ε - 1) ^ 2) * B := by
  have hρ : ρ ^ 2 < 1 := by nlinarith
  set ψ : (ι → Bool) → ℝ := fun ε => σ.φ ε - 1 with hψ
  have hψ0 : Graupel.Rejection.Abstract.average ψ = 0 := by
    have := σ.mean
    unfold Graupel.Rejection.Abstract.average at this ⊢
    simp only [hψ, sum_sub_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
      nsmul_eq_mul, mul_one]
    rw [sub_div, this]; push_cast; field_simp; ring
  set v := Graupel.Rejection.Abstract.average (fun ε => ψ ε ^ 2) with hv
  have hv0 : 0 ≤ v := by rw [hv]; unfold Graupel.Rejection.Abstract.average; positivity
  have hE := Asm.exp1_f0 L h0 h1
  set d := L.d ρ with hd
  have hdd : d = fun k => if k = 0 then 0 else L.c ρ k := Asm.d_eq L ρ
  let hn : ℕ → (ι → ℝ) → ℝ := fun n x => (∏ i, L.f0 ρ (x i)) - 1 - ∑ K ∈ range n, ChaosExp.gK d K x
  have hlim : Tendsto (fun n => ∫ x, hn n x ^ 2 ∂(gaussian ι)) atTop (𝓝 0) := by
    have := ChaosExp.tendsto_E (ι := ι) hE
    simpa [hn, hdd] using this
  have hmem : ∀ n, MemLp (hn n) 2 (gaussian ι) := fun n =>
    (((ChaosExp.memLp_prodf hE.meas hE.memLp).sub (memLp_const 1)).sub
      (memLp_finsetSum _ fun K _ => ChaosExp.memLp_gK d K))
  have eGK : ∀ K, PiW ψ (rot U (ChaosExp.gK d K)) = GKW ψ d U K := fun K => by
    funext y
    unfold GKW FrKW ChaosExp.gK PiW rot Graupel.Rejection.Abstract.average
    simp only [Finset.sum_apply, mul_sum]
    rw [← sum_div, sum_comm]
  have eD : ∀ n y, (srcS1 L ρ U σ).F ρ y - L.F ρ U y =
      ∑ K ∈ range n, GKW ψ d U K y + PiW ψ (rot U (hn n)) y := fun n y => by
    rw [PiW_lin, hψ0, srcS1_sub L hρ hU σ y]
    simp only [eGK]
    ring
  have mG : ∀ n, MemLp (fun y => ∑ K ∈ range n, GKW ψ d U K y) 2 (gaussian ι) := fun n =>
    memLp_finsetSum _ fun K _ => memLp_GKW A W ψ d hU K
  have mR : ∀ n, MemLp (PiW ψ (rot U (hn n))) 2 (gaussian ι) := fun n => by
    unfold PiW rot Graupel.Rejection.Abstract.average
    simp only [div_eq_inv_mul]
    exact (memLp_finsetSum _ fun ε _ => ((hmem n).comp_measurePreserving
      (S2.mix_inv hU ε)).const_mul (ψ ε)).const_mul _
  have key : ∀ n, √(∫ y, ((srcS1 L ρ U σ).F ρ y - L.F ρ U y) ^ 2 ∂(gaussian ι)) ≤
      √(v * B) + √(v * ∫ x, hn n x ^ 2 ∂(gaussian ι)) := fun n => by
    simp_rw [eD n]
    refine (ChaosExp.sqrt_add_le (mG n) (mR n)).trans (add_le_add ?_ ?_)
    · refine Real.sqrt_le_sqrt ?_
      rw [integral_sum_GKW_sq A W ψ d hU n]
      calc ∑ K ∈ range n, ∫ y, GKW ψ d U K y ^ 2 ∂(gaussian ι) ≤ ∑ K ∈ range n, v * b K :=
            sum_le_sum fun K _ => hb K
        _ = v * ∑ K ∈ range n, b K := by rw [mul_sum]
        _ ≤ v * B := mul_le_mul_of_nonneg_left (hB n) hv0
    · exact Real.sqrt_le_sqrt (jensenW ψ hU (hmem n))
  have hl2 : Tendsto (fun n => √(v * B) + √(v * ∫ x, hn n x ^ 2 ∂(gaussian ι))) atTop (𝓝 (√(v * B))) := by
    have : Tendsto (fun n => √(v * ∫ x, hn n x ^ 2 ∂(gaussian ι))) atTop (𝓝 0) := by
      have := ((hlim.const_mul v).sqrt)
      simpa using this
    simpa using this.const_add (√(v * B))
  have hfin := ge_of_tendsto' hl2 key
  have hB0 : 0 ≤ v * B := by
    have := key 0
    have hs : 0 ≤ B := by simpa using hB 0
    exact mul_nonneg hv0 hs
  have hI : 0 ≤ ∫ y, ((srcS1 L ρ U σ).F ρ y - L.F ρ U y) ^ 2 ∂(gaussian ι) :=
    integral_nonneg fun y => sq_nonneg _
  calc ∫ y, ((srcS1 L ρ U σ).F ρ y - L.F ρ U y) ^ 2 ∂(gaussian ι)
      = √(∫ y, ((srcS1 L ρ U σ).F ρ y - L.F ρ U y) ^ 2 ∂(gaussian ι)) ^ 2 := (Real.sq_sqrt hI).symm
    _ ≤ √(v * B) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hfin 2
    _ = v * B := Real.sq_sqrt hB0

end Mldsa.LawG.Ad
