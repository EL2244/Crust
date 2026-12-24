import Graupel.Proof.Rejection.ChaosExpPars
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
open scoped ENNReal NNReal Nat

set_option linter.unusedSectionVars false

namespace Mldsa.LawG

namespace ChaosExp

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma memLp_FrK (hW : WickS ι) (hL : L2S ι) (d : ℕ → ℝ) {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1)
    (r K : ℕ) : MemLp (FrK d U r K) 2 (gaussian ι) := by
  rw [hL.FrK_eq d U r K hU]
  simpa using hW.memLp (FP d U r K) 2

lemma memLp_GK (hW : WickS ι) (hL : L2S ι) (d : ℕ → ℝ) {U : Matrix ι ι ℝ} (hU : Uᵀ * U = 1)
    (K : ℕ) : MemLp (GK d U K) 2 (gaussian ι) := by
  have : GK d U K = fun y => ∑ r ∈ Icc 1 (Fintype.card ι), FrK d U r K y := rfl
  rw [this]
  exact memLp_finsetSum _ fun r _ => memLp_FrK hW hL d hU r K

lemma memLp_GK_shift (hW : WickS ι) (hL : L2S ι) (d : ℕ → ℝ) {U : Matrix ι ι ℝ}
    (hU : Uᵀ * U = 1) (K : ℕ) (v : ι → ℝ) : MemLp (fun y => GK d U K (y - v)) 2 (gaussian ι) := by
  have : (fun y => GK d U K (y - v)) =
      fun y => ∑ r ∈ Icc 1 (Fintype.card ι), wick (transl (-v) (FP d U r K)) y := by
    funext y
    unfold GK
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [hW.transl, hL.FrK_eq d U r K hU, sub_eq_add_neg]
  rw [this]
  exact memLp_finsetSum _ fun r _ => by simpa using hW.memLp (transl (-v) (FP d U r K)) 2

lemma integral_GK_mul (hW : WickS ι) (hL : L2S ι) (d : ℕ → ℝ) {U : Matrix ι ι ℝ}
    (hU : Uᵀ * U = 1) {K K' : ℕ} (h : K ≠ K') :
    ∫ y, GK d U K y * GK d U K' y ∂(gaussian ι) = 0 := by
  have e : ∀ y, GK d U K y * GK d U K' y = ∑ r ∈ Icc 1 (Fintype.card ι),
      ∑ r' ∈ Icc 1 (Fintype.card ι), FrK d U r K y * FrK d U r' K' y := fun y => by
    unfold GK
    rw [Finset.sum_mul_sum]
  simp_rw [e]
  have hi : ∀ r ∈ Icc 1 (Fintype.card ι), ∀ r' ∈ Icc 1 (Fintype.card ι),
      Integrable (fun y => FrK d U r K y * FrK d U r' K' y) (gaussian ι) := fun r _ r' _ =>
    (memLp_FrK hW hL d hU r K).integrable_mul (memLp_FrK hW hL d hU r' K')
  have hi2 : ∀ r ∈ Icc 1 (Fintype.card ι), Integrable (fun y => ∑ r' ∈ Icc 1 (Fintype.card ι),
      FrK d U r K y * FrK d U r' K' y) (gaussian ι) := fun r hr => integrable_finsetSum _ (hi r hr)
  rw [integral_finsetSum _ hi2]
  refine Finset.sum_eq_zero fun r hr => ?_
  rw [integral_finsetSum _ (hi r hr)]
  exact Finset.sum_eq_zero fun r' _ => hL.orth d U r r' K K' hU h

lemma integral_sum_GK_sq (hW : WickS ι) (hL : L2S ι) (d : ℕ → ℝ) {U : Matrix ι ι ℝ}
    (hU : Uᵀ * U = 1) (K0 n : ℕ) :
    ∫ y, (∑ j ∈ range n, GK d U (K0 + j) y) ^ 2 ∂(gaussian ι) =
      ∑ j ∈ range n, ∫ y, GK d U (K0 + j) y ^ 2 ∂(gaussian ι) := by
  have e : ∀ y, (∑ j ∈ range n, GK d U (K0 + j) y) ^ 2 =
      ∑ j ∈ range n, ∑ j' ∈ range n, GK d U (K0 + j) y * GK d U (K0 + j') y := fun y => by
    rw [sq, Finset.sum_mul_sum]
  simp_rw [e]
  have hi : ∀ j ∈ range n, ∀ j' ∈ range n,
      Integrable (fun y => GK d U (K0 + j) y * GK d U (K0 + j') y) (gaussian ι) := fun j _ j' _ =>
    (memLp_GK hW hL d hU _).integrable_mul (memLp_GK hW hL d hU _)
  have hi2 : ∀ j ∈ range n, Integrable (fun y => ∑ j' ∈ range n,
      GK d U (K0 + j) y * GK d U (K0 + j') y) (gaussian ι) := fun j hj => integrable_finsetSum _ (hi j hj)
  rw [integral_finsetSum _ hi2]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [integral_finsetSum _ (hi j hj), Finset.sum_eq_single j
    (fun j' _ hne => integral_GK_mul hW hL d hU (by omega)) (fun h' => absurd hj h')]
  simp only [sq]

noncomputable def Rn (f : ℝ → ℝ) (d : ℕ → ℝ) (U : Matrix ι ι ℝ) (n : ℕ) (y : ι → ℝ) : ℝ :=
  Pi (rot U fun x => ∏ i, f (x i)) y - 1 - ∑ K ∈ range n, GK d U K y

lemma Rn_eq (f : ℝ → ℝ) (d : ℕ → ℝ) (U : Matrix ι ι ℝ) (n : ℕ) (y : ι → ℝ) :
    Rn f d U n y = Pi (rot U fun x => (∏ i, f (x i)) - 1 - ∑ K ∈ range n, gK d K x) y := by
  rw [Pi_rot_sub, Pi_rot_sub, Pi_rot_const, Pi_rot_sum, Rn]
  simp_rw [GK_eq]

lemma Rn_split (f : ℝ → ℝ) (d : ℕ → ℝ) (U : Matrix ι ι ℝ) (K0 n : ℕ) (y : ι → ℝ) :
    Rn f d U K0 y = ∑ j ∈ range n, GK d U (K0 + j) y + Rn f d U (K0 + n) y := by
  simp only [Rn]
  rw [Finset.sum_range_add]
  ring

lemma core (hW : WickS ι) {f : ℝ → ℝ} {c : ℕ → ℝ} {U : Matrix ι ι ℝ} (hE : Exp1 f c)
    (hU : Uᵀ * U = 1) :
    MemLp (Pi (rot U fun x => ∏ i, f (x i))) 2 (gaussian ι) ∧
    (∀ n, MemLp (Rn f (fun k => if k = 0 then 0 else c k) U n) 2 (gaussian ι)) ∧
    Tendsto (fun n => ∫ y, Rn f (fun k => if k = 0 then 0 else c k) U n y ^ 2 ∂(gaussian ι)) atTop
      (𝓝 0) := by
  have hΦ := memLp_prodf (ι := ι) hE.meas hE.memLp
  have hEn : ∀ n, MemLp (fun x => (∏ i, f (x i)) - 1 -
      ∑ K ∈ range n, gK (fun k => if k = 0 then 0 else c k) K x) 2 (gaussian ι) := fun n =>
    (hΦ.sub (memLp_const 1)).sub (memLp_finsetSum _ fun K _ => memLp_gK _ K)
  have hR : ∀ n, Rn f (fun k => if k = 0 then 0 else c k) U n =
      Pi (rot U fun x => (∏ i, f (x i)) - 1 -
        ∑ K ∈ range n, gK (fun k => if k = 0 then 0 else c k) K x) := fun n =>
    funext fun y => Rn_eq f _ U n y
  refine ⟨(hW.contract U _ hU hΦ).1, fun n => ?_, ?_⟩
  · rw [hR n]; exact (hW.contract U _ hU (hEn n)).1
  · refine squeeze_zero (fun n => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_)
      (tendsto_E (ι := ι) hE)
    rw [hR n]
    exact (hW.contract U _ hU (hEn n)).2

end ChaosExp

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open Mldsa.LawG.ChaosExp in
theorem expS (hW : WickS ι) (hL : L2S ι) : ExpS ι where
  l2 := by
    intro f c U K0 hE hU
    obtain ⟨hF, hR, hT⟩ := core hW hE hU
    refine ⟨hF, ?_⟩
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun j => integral_nonneg fun _ => sq_nonneg _)]
    set d : ℕ → ℝ := fun k => if k = 0 then 0 else c k with hd
    change Tendsto _ atTop (𝓝 (∫ y, Rn f d U K0 y ^ 2 ∂(gaussian ι)))
    have e1 : ∀ n, ∑ j ∈ range n, ∫ y, GK d U (K0 + j) y ^ 2 ∂(gaussian ι) =
        ∫ y, (Rn f d U K0 y + -Rn f d U (K0 + n) y) ^ 2 ∂(gaussian ι) := fun n => by
      rw [← integral_sum_GK_sq hW hL d hU K0 n]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only
      rw [Rn_split f d U K0 n y]
      ring
    simp_rw [e1]
    have hB : Tendsto (fun n => √(∫ y, Rn f d U (K0 + n) y ^ 2 ∂(gaussian ι))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => ∫ y, Rn f d U (n + K0) y ^ 2 ∂(gaussian ι)) atTop (𝓝 0) :=
        (tendsto_add_atTop_iff_nat K0).2 hT
      have h2 : Tendsto (fun n => ∫ y, Rn f d U (K0 + n) y ^ 2 ∂(gaussian ι)) atTop (𝓝 0) :=
        h1.congr fun n => by rw [add_comm]
      simpa using h2.sqrt
    have hC : Tendsto (fun n => √(∫ y, (Rn f d U K0 y + -Rn f d U (K0 + n) y) ^ 2 ∂(gaussian ι)))
        atTop (𝓝 (√(∫ y, Rn f d U K0 y ^ 2 ∂(gaussian ι)))) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hB
      have hneg : MemLp (fun y => -Rn f d U (K0 + n) y) 2 (gaussian ι) := (hR (K0 + n)).neg
      have u1 := sqrt_add_le (hR K0) hneg
      have u2 := sqrt_add_le (f := fun y => Rn f d U K0 y + -Rn f d U (K0 + n) y)
        (g := Rn f d U (K0 + n)) ((hR K0).add hneg) (hR (K0 + n))
      have e2 : ∫ y, (-Rn f d U (K0 + n) y) ^ 2 ∂(gaussian ι) = ∫ y, Rn f d U (K0 + n) y ^ 2 ∂(gaussian ι) := by
        simp only [neg_sq]
      have e3 : ∫ y, (Rn f d U K0 y + -Rn f d U (K0 + n) y + Rn f d U (K0 + n) y) ^ 2 ∂(gaussian ι) =
          ∫ y, Rn f d U K0 y ^ 2 ∂(gaussian ι) := by
        congr 1; funext y; ring
      rw [e2] at u1
      rw [e3] at u2
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    have h2 := hC.pow 2
    rw [Real.sq_sqrt (integral_nonneg fun y => sq_nonneg (Rn f d U K0 y))] at h2
    refine h2.congr fun n => ?_
    exact Real.sq_sqrt (integral_nonneg fun y => sq_nonneg _)
  shifted := by
    intro f c U K0 v N T hE hU hN hG hT
    obtain ⟨hF, hR, hlim⟩ := core hW hE hU
    set d : ℕ → ℝ := fun k => if k = 0 then 0 else c k with hd
    have hT0 : 0 ≤ T := by simpa using hT 0
    have hQ : Tendsto (fun n => eLpNorm (Rn f d U (K0 + n)) 2 (gaussian ι)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n => ∫ y, Rn f d U (n + K0) y ^ 2 ∂(gaussian ι)) atTop (𝓝 0) :=
        (tendsto_add_atTop_iff_nat K0).2 hlim
      have h2 : Tendsto (fun n => ∫ y, Rn f d U (K0 + n) y ^ 2 ∂(gaussian ι)) atTop (𝓝 0) :=
        h1.congr fun n => by rw [add_comm]
      have h3 := ENNReal.tendsto_ofReal h2.sqrt
      simp only [Real.sqrt_zero, ENNReal.ofReal_zero] at h3
      exact h3.congr fun n => (eLpNorm_two_eq (hR (K0 + n))).symm
    have hm : TendstoInMeasure (gaussian ι) (fun n => Rn f d U (K0 + n)) atTop 0 :=
      tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (by simpa using hQ)
    obtain ⟨ns, -, hae⟩ := hm.exists_seq_tendsto_ae
    have hae' := ae_shift hae v
    have hS : ∀ᵐ y ∂(gaussian ι), Tendsto (fun i => ∑ j ∈ range (ns i), GK d U (K0 + j) (y - v)) atTop
        (𝓝 (Rn f d U K0 (y - v))) := by
      filter_upwards [hae'] with y hy
      have h1 : Tendsto (fun i => Rn f d U K0 (y - v) - Rn f d U (K0 + ns i) (y - v)) atTop
          (𝓝 (Rn f d U K0 (y - v) - 0)) := tendsto_const_nhds.sub (by simpa using hy)
      rw [sub_zero] at h1
      refine h1.congr fun i => ?_
      rw [Rn_split f d U K0 (ns i) (y - v)]
      ring
    have hmem : ∀ n, MemLp (fun y => ∑ j ∈ range n, GK d U (K0 + j) (y - v)) 2 (gaussian ι) := fun n =>
      memLp_finsetSum _ fun j _ => memLp_GK_shift hW hL d hU (K0 + j) v
    have hbound : ∀ n, ∫ y, (∑ j ∈ range n, GK d U (K0 + j) (y - v)) ^ 2 ∂(gaussian ι) ≤ T ^ 2 :=
      fun n => by
        have h1 := sqrt_sum_le (μ := gaussian ι) (range n)
          (F := fun j y => GK d U (K0 + j) (y - v)) fun j _ => memLp_GK_shift hW hL d hU (K0 + j) v
        have h2 : ∑ j ∈ range n, √(∫ y, GK d U (K0 + j) (y - v) ^ 2 ∂(gaussian ι)) ≤ T := by
          refine le_trans (Finset.sum_le_sum fun j _ => ?_) (hT n)
          calc √(∫ y, GK d U (K0 + j) (y - v) ^ 2 ∂(gaussian ι)) ≤ √(N j ^ 2) := Real.sqrt_le_sqrt (hG j)
            _ = N j := Real.sqrt_sq (hN j)
        have h3 := h1.trans h2
        have h4 := Real.sq_sqrt (integral_nonneg (μ := gaussian ι) fun y =>
          sq_nonneg (∑ j ∈ range n, GK d U (K0 + j) (y - v)))
        rw [← h4]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h3 2
    obtain ⟨hmemR, hint⟩ := fatou_sq (μ := gaussian ι)
      (g := fun i y => ∑ j ∈ range (ns i), GK d U (K0 + j) (y - v))
      (G := fun y => Rn f d U K0 (y - v)) (T := T) (fun i => (hmem (ns i)).aestronglyMeasurable) hS
      (fun i => (hmem (ns i)).integrable_sq) (fun i => hbound (ns i))
    refine ⟨?_, hint⟩
    have hsum : MemLp (fun y => ∑ K ∈ range K0, GK d U K (y - v)) 2 (gaussian ι) :=
      memLp_finsetSum _ fun K _ => memLp_GK_shift hW hL d hU K v
    have h3 : MemLp (fun y => Rn f d U K0 (y - v) + 1 + ∑ K ∈ range K0, GK d U K (y - v)) 2
        (gaussian ι) := (hmemR.add (memLp_const 1)).add hsum
    have e : (fun y => Pi (rot U fun x => ∏ i, f (x i)) (y - v)) =
        fun y => Rn f d U K0 (y - v) + 1 + ∑ K ∈ range K0, GK d U K (y - v) := by
      funext y; simp only [Rn]; ring
    rw [e]; exact h3

end Mldsa.LawG
