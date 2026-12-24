import Graupel.Proof.GNormL4All
import Graupel.Proof.Rejection.AdPrimA
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal NNReal

namespace Mldsa.LawG.At120

variable {Ω : Type} [Fintype Ω] {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Hnorm

lemma mom_of_nrm {g : (ι → ℝ) → ℝ} {p : ℝ} {q : ℕ} (hpq : p = ((2 * q : ℕ) : ℝ)) (hq : 1 ≤ q)
    {N : ℝ} (hN : 0 ≤ N) (h : nrm (gaussian ι) p g ≤ N) : ∫ y, g y ^ (2 * q) ∂(gaussian ι) ≤ N ^ (2 * q) := by
  unfold nrm at h
  subst hpq
  have hp : (0 : ℝ) < ((2 * q : ℕ) : ℝ) := by exact_mod_cast (show 0 < 2 * q by omega)
  have e : ∀ y, |g y| ^ ((2 * q : ℕ) : ℝ) = g y ^ (2 * q) := fun y => by
    rw [Real.rpow_natCast, pow_abs]
    exact abs_of_nonneg (Even.pow_nonneg ⟨q, by ring⟩ _)
  have hI : 0 ≤ ∫ y, |g y| ^ ((2 * q : ℕ) : ℝ) ∂(gaussian ι) := integral_nonneg fun y => by positivity
  have h2 := Real.rpow_le_rpow (by positivity) h hp.le
  rw [← Real.rpow_mul hI, one_div_mul_cancel hp.ne', Real.rpow_one, Real.rpow_natCast] at h2
  have e2 : ∫ y, |g y| ^ ((2 * q : ℕ) : ℝ) ∂(gaussian ι) = ∫ y, g y ^ (2 * q) ∂(gaussian ι) :=
    integral_congr_ae (ae_of_all _ e)
  rw [e2] at h2
  exact h2

lemma n2_sq (g : (ι → ℝ) → ℝ) : Num.n2 g ^ 2 = ∫ y, g y ^ 2 ∂(gaussian ι) := by
  unfold Num.n2; rw [Real.sq_sqrt (integral_nonneg fun y => sq_nonneg _)]

lemma tail_partial {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j) {A B : ℝ}
    (hA : ∑ K ∈ Ico 64 80, f K ≤ A) (hB : ∀ n, ∑ j ∈ range n, f (80 + j) ≤ B) (n : ℕ) :
    ∑ j ∈ range n, f (64 + j) ≤ A + B := by
  have hA' : ∑ j ∈ range 16, f (64 + j) ≤ A := by
    rw [Finset.sum_Ico_eq_sum_range] at hA; simpa using hA
  have hB0 : 0 ≤ B := by simpa using hB 0
  by_cases h : n ≤ 16
  · have : ∑ j ∈ range n, f (64 + j) ≤ ∑ j ∈ range 16, f (64 + j) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun j _ _ => hf _
    linarith
  · have h' : 16 ≤ n := by omega
    have e : ∑ j ∈ range n, f (64 + j) = ∑ j ∈ range 16, f (64 + j) + ∑ j ∈ range (n - 16), f (80 + j) := by
      rw [← Finset.sum_range_add_sum_Ico _ h', Finset.sum_Ico_eq_sum_range]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      congr 1; omega
    rw [e]; linarith [hB (n - 16)]

lemma K1_sub : K1 ⊆ range 80 := by
  intro k hk
  simp only [K1, mem_image, mem_Icc] at hk
  obtain ⟨j, ⟨h1, h2⟩, rfl⟩ := hk
  simp; omega

lemma sum_K1 (d : ℕ → ℝ) (U : Matrix ι ι ℝ) (y : ι → ℝ) :
    ∑ K ∈ range 80, (if K ∈ K1 then FrK d U 1 K y else 0) = ∑ k ∈ K1, FrK d U 1 k y := by
  rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 K1_sub]

end Hnorm

open Mldsa.LawG.At120.Hnorm

theorem normOK_of (L : Law Ω) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) {U : Matrix ι ι ℝ}
    (c : Ctx (L.d ρ) U) (hR : SpecRem ι) (nc : Ad.NormC (Fin 4)) (hq : nc.q = ![10, 6, 3, 1])
    (hN : ∀ π, (![1 / 2 ^ 16, 1 / 2 ^ 21, 1 / 2 ^ 41, 1 / 2 ^ 110] : Fin 4 → ℝ) π ≤ nc.N π)
    (hK : nc.K1 = K1) (hn1 : ∀ k ∈ K1, (n1q k : ℝ) ≤ nc.n1 k) (hNA : (1 : ℝ) / 2 ^ 47 ≤ nc.NA) :
    Ad.NormOK (L.F ρ U) (L.d ρ) U nc := by
  have hU := c.flat.orth
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by rw [c.card]; norm_num)
  have hW := wickS0 ι
  have h2 := l2S0 ι
  have hE := expS0 ι
  set d := L.d ρ with hd
  obtain ⟨s30, s20, s12, s6, sn1, smid, sna⟩ := Hl4.specL4 d U c
  have hρ2 : ρ ^ 2 < 1 := by nlinarith
  have tF : Ad.Tame (L.F ρ U) := by
    have := Ad.PrimP.tame_srcF (Ad.srcG L ρ U) h0 h1
    rwa [Ad.srcG_F L hρ2 hU] at this
  have tFr : ∀ r K, Ad.Tame (FrK d U r K) := fun r K => Ad.PrimP.tame_FrK d U r K
  have tGK : ∀ K, Ad.Tame (GK d U K) := fun K => Ad.Tame.sum _ fun r _ => tFr r K
  have t20 : Ad.Tame (Num.P20 d U) := Ad.Tame.sum _ fun K _ => tFr 1 K
  have t12 : Ad.Tame (Num.P12 d U) :=
    (Ad.Tame.sum _ fun K _ => Ad.Tame.sum _ fun r _ => tFr r K).add (Ad.Tame.sum _ fun K _ => tFr 1 K)
  have t6 : Ad.Tame (Num.P6 d U) := Ad.Tame.sum _ fun K _ => tGK K
  have tR : Ad.Tame (Asm.Rem L ρ U) :=
    (tF.sub (Ad.Tame.const 1)).sub (Ad.Tame.sum _ fun K _ => tGK K)
  obtain ⟨hF, hs⟩ := hE.l2 (L.f0 ρ) (L.c ρ) U 64 (Asm.exp1_f0 L h0 h1) hU
  have hs' : HasSum (fun j => ∫ y, GK d U (64 + j) y ^ 2 ∂(gaussian ι)) (∫ y, Asm.Rem L ρ U y ^ 2 ∂(gaussian ι)) := hs
  have hR' := hR d U c
  have remB : ∫ y, Asm.Rem L ρ U y ^ 2 ∂(gaussian ι) ≤ 1 / 2 ^ 221 + 1 / 2 ^ 230 :=
    le_of_tendsto' hs'.tendsto_sum_nat fun n =>
      tail_partial (f := fun K => ∫ y, GK d U K y ^ 2 ∂(gaussian ι)) (fun j => integral_nonneg fun y => sq_nonneg _)
        smid hR' n
  have hq0 : ∀ π, 1 ≤ nc.q π := fun π => by rw [hq]; fin_cases π <;> simp
  refine ⟨⟨![Num.P20 d U, Num.P12 d U, Num.P6 d U, Asm.Rem L ρ U], ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro π; fin_cases π
    exacts [t20, t12, t6, tR]
  · intro y
    rw [Fin.sum_univ_four]
    change L.F ρ U y = 1 + (Num.P20 d U y + Num.P12 d U y + Num.P6 d U y + Asm.Rem L ρ U y)
    rw [Asm.low_sum, Asm.Rem]; ring
  · have hN0 : (1 : ℝ) / 2 ^ 16 ≤ nc.N 0 := by simpa using hN 0
    have hN1 : (1 : ℝ) / 2 ^ 21 ≤ nc.N 1 := by simpa using hN 1
    have hN2 : (1 : ℝ) / 2 ^ 41 ≤ nc.N 2 := by simpa using hN 2
    have hN3 : (1 : ℝ) / 2 ^ 110 ≤ nc.N 3 := by simpa using hN 3
    have q0 : nc.q 0 = 10 := by rw [hq]; rfl
    have q1 : nc.q 1 = 6 := by rw [hq]; rfl
    have q2 : nc.q 2 = 3 := by rw [hq]; rfl
    have q3 : nc.q 3 = 1 := by rw [hq]; rfl
    intro π
    fin_cases π
    · show ∫ y, Num.P20 d U y ^ (2 * nc.q 0) ∂(gaussian ι) ≤ nc.N 0 ^ (2 * nc.q 0)
      rw [q0]
      refine (mom_of_nrm (q := 10) (N := 1 / 2 ^ 16) (by norm_num) (by norm_num) (by positivity) s20).trans ?_
      exact pow_le_pow_left₀ (by norm_num) hN0 _
    · show ∫ y, Num.P12 d U y ^ (2 * nc.q 1) ∂(gaussian ι) ≤ nc.N 1 ^ (2 * nc.q 1)
      rw [q1]
      refine (mom_of_nrm (q := 6) (N := 1 / 2 ^ 21) (by norm_num) (by norm_num) (by positivity) s12).trans ?_
      exact pow_le_pow_left₀ (by norm_num) hN1 _
    · show ∫ y, Num.P6 d U y ^ (2 * nc.q 2) ∂(gaussian ι) ≤ nc.N 2 ^ (2 * nc.q 2)
      rw [q2]
      refine (mom_of_nrm (q := 3) (N := 1 / 2 ^ 41) (by norm_num) (by norm_num) (by positivity) s6).trans ?_
      exact pow_le_pow_left₀ (by norm_num) hN2 _
    · show ∫ y, Asm.Rem L ρ U y ^ (2 * nc.q 3) ∂(gaussian ι) ≤ nc.N 3 ^ (2 * nc.q 3)
      rw [q3]
      have : (1 / 2 ^ 221 + 1 / 2 ^ 230 : ℝ) ≤ (1 / 2 ^ 110) ^ (2 * 1) := by norm_num
      exact remB.trans (this.trans (pow_le_pow_left₀ (by norm_num) hN3 _))
  · intro k hk
    rw [hK] at hk
    refine (sn1 k hk).trans ?_
    have h0' : (0 : ℝ) ≤ n1q k := by
      have : (0 : ℚ) ≤ n1q k := by
        unfold n1q; split
        · rename_i x _; positivity
        · exact le_refl 0
      exact_mod_cast this
    exact pow_le_pow_left₀ h0' (hn1 k hk) 2
  ·
    rw [hK]
    obtain ⟨-, hs80⟩ := hE.l2 (L.f0 ρ) (L.c ρ) U 80 (Asm.exp1_f0 L h0 h1) hU
    set R80 : (ι → ℝ) → ℝ := fun y => L.F ρ U y - 1 - ∑ K ∈ range 80, GK d U K y with hR80
    have hs80' : HasSum (fun j => ∫ y, GK d U (80 + j) y ^ 2 ∂(gaussian ι)) (∫ y, R80 y ^ 2 ∂(gaussian ι)) := hs80
    have r80 : ∫ y, R80 y ^ 2 ∂(gaussian ι) ≤ 1 / 2 ^ 230 :=
      le_of_tendsto' hs80'.tendsto_sum_nat fun n => hR' n
    have eE : (fun y => L.F ρ U y - 1 - ∑ k ∈ K1, FrK d U 1 k y) =
        fun y => ∑ K ∈ range 80, AK d U K y + R80 y := by
      funext y
      simp only [AK, hR80, Finset.sum_sub_distrib, sum_K1]
      ring
    have mGK : ∀ K, MemLp (GK d U K) 2 (gaussian ι) := fun K => by
      simpa using Asm.GK_mem hW h2 d hU K 2
    have mFr : ∀ r K, MemLp (FrK d U r K) 2 (gaussian ι) := fun r K => by
      simpa using Asm.FrK_mem hW h2 d hU r K 2
    have mAK : ∀ K, MemLp (AK d U K) 2 (gaussian ι) := fun K => by
      unfold AK
      split_ifs
      · exact (mGK K).sub (mFr 1 K)
      · simpa using mGK K
    have hF2 : MemLp (L.F ρ U) 2 (gaussian ι) := hF
    have mR80 : MemLp R80 2 (gaussian ι) := (hF2.sub (memLp_const 1)).sub (memLp_finsetSum _ fun K _ => mGK K)
    have mS : MemLp (fun y => ∑ K ∈ range 80, AK d U K y) 2 (gaussian ι) := by
      exact memLp_finsetSum (range 80) fun K _ => mAK K
    have mk : Num.n2 (fun y => ∑ K ∈ range 80, AK d U K y + R80 y) ≤
        ∑ K ∈ range 80, Num.n2 (AK d U K) + Num.n2 R80 := by
      have a1 := Num.n2_sum_le (ι := ι) (Finset.univ : Finset (Fin 2))
        ![fun y => ∑ K ∈ range 80, AK d U K y, R80] (fun i _ => by fin_cases i <;> simpa)
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at a1
      exact a1.trans (add_le_add (Num.n2_sum_le _ _ fun K _ => mAK K) le_rfl)
    have cs : (∑ K ∈ range 80, Num.n2 (AK d U K)) ^ 2 ≤ 80 * ∑ K ∈ range 80, Num.n2 (AK d U K) ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := range 80) (f := fun K => Num.n2 (AK d U K))
      simpa using this
    have sq80 : ∑ K ∈ range 80, Num.n2 (AK d U K) ^ 2 ≤ 1 / 2 ^ 102 := by
      simpa [n2_sq] using sna
    have hS0 : 0 ≤ ∑ K ∈ range 80, Num.n2 (AK d U K) := sum_nonneg fun K _ => Num.n2_nonneg _
    have hA : ∑ K ∈ range 80, Num.n2 (AK d U K) ≤ √(80 / 2 ^ 102) := by
      rw [show (80 : ℝ) / 2 ^ 102 = 80 * (1 / 2 ^ 102) by ring]
      refine Real.le_sqrt_of_sq_le (cs.trans ?_)
      exact mul_le_mul_of_nonneg_left sq80 (by norm_num)
    have hB : Num.n2 R80 ≤ 1 / 2 ^ 115 := by
      unfold Num.n2
      rw [show (1 : ℝ) / 2 ^ 115 = √(1 / 2 ^ 230) by
        rw [show (1 : ℝ) / 2 ^ 230 = (1 / 2 ^ 115) ^ 2 by norm_num, Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt r80
    have hnum : √(80 / 2 ^ 102 : ℝ) + 1 / 2 ^ 115 ≤ 1 / 2 ^ 47 := by
      have : √(80 / 2 ^ 102 : ℝ) ≤ 1 / 2 ^ 47 - 1 / 2 ^ 115 :=
        Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
      linarith
    have hn2 : Num.n2 (fun y => L.F ρ U y - 1 - ∑ k ∈ K1, FrK d U 1 k y) ≤ nc.NA := by
      rw [eE]; linarith [mk, hA, hB, hnum, hNA]
    have := pow_le_pow_left₀ (Num.n2_nonneg _) hn2 2
    rwa [n2_sq] at this

end Mldsa.LawG.At120
