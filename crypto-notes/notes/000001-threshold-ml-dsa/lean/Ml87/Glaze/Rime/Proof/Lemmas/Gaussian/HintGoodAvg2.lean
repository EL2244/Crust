import Ml87.Glaze.Rime.Proof.Lemmas.Gaussian.HintDefs2
import Ml87.Glaze.Rime.Proof.Lemmas.Gaussian.HintGoodAvg
import Ml87.Glaze.Rime.Proof.Lemmas.Smoothing.Dual
import Ml87.Glaze.Rime.Proof.Lemmas.Smoothing.One
-- A copy of `Rime.Proof.Lemmas.Gaussian.HintGoodAvg2`, cut to what is used here, with no constant changed.
open Common Common.Smoothing Rime.Lemmas.Hints Rime.Lemmas.Smoothing

open scoped BigOperators ENNReal
open Real Finset Matrix

namespace Rime.Lemmas.GaussianHints.Good
open Common (Fq)
open Common.Smoothing (Rq nega rmul)
open Common.Smoothing (th dualVar epsM slots dualVec)
open Rime.Lemmas.Smoothing (SJ IJ WJ)
open Rime.Lemmas.Binding (Ex ind)
open Rime.Lemmas.Ring

theorem term_eq_kl {k l : ℕ} (f1 f2 : Fq → ℝ) (A : Ring.Mat k l) (a : Fin k × Fin 256 → Fq) :
    ∏ i, (Sum.elim (fun _ => f1) (fun _ => f2) i : Fq → ℝ) (((Ring.barA A)ᵀ *ᵥ a) i) =
      (∏ c : Fin l, ∏ i, f1 (colMapK (fun r j => a (r, j)) (fun r => A r c) i)) *
        ∏ r : Fin k, ∏ j, f2 (a (r, j)) := by
  rw [Fintype.prod_sum_type, Fintype.prod_prod_type, Fintype.prod_prod_type]
  simp only [Sum.elim_inl, Sum.elim_inr, barA_inl, barA_inr]

theorem lhs_eq_kl {k l : ℕ} (f1 f2 : Fq → ℝ) :
    (∑ A : Ring.Mat k l, (∑ a : Fin k × Fin 256 → Fq,
        ∏ i, (Sum.elim (fun _ => f1) (fun _ => f2) i : Fq → ℝ) (((Ring.barA A)ᵀ *ᵥ a) i) - 1)) =
      ∑ B : Fin l → Fin k → Rq,
        (∑ v : Fin k → Rq, (∏ c, ∏ i, f1 (colMapK v (B c) i)) * ∏ r, ∏ i, f2 (v r i) - 1) := by
  refine Eq.trans (Finset.sum_congr rfl fun A _ => ?_)
    (sum_swap (α := Fin k) (β := Fin l) (γ := Rq) (fun B =>
      ∑ v : Fin k → Rq, (∏ c, ∏ i, f1 (colMapK v (B c) i)) * ∏ r, ∏ i, f2 (v r i) - 1))
  refine congrArg (· - (1 : ℝ)) ?_
  refine Eq.trans (Finset.sum_congr rfl fun a _ => term_eq_kl f1 f2 A a)
    (sum_curry (α := Fin k) (β := Fin 256) (γ := Fq) (fun v =>
      (∏ c : Fin l, ∏ i, f1 (colMapK v (fun r => A r c) i)) * ∏ r, ∏ i, f2 (v r i)))

theorem hrange_WJK {k : ℕ} (v : Fin k → Rq) (h : Rq) : h ∈ Smoothing.WJ (JofK v) ↔ h ∈ Set.range (colMapK v) :=
  (Smoothing.mem_WJ (JofK v) h).trans (range_colMapK v h)

theorem hmem_WJK {k : ℕ} (v : Fin k → Rq) (r : Fin k) : v r ∈ Smoothing.WJ (JofK v) :=
  (Smoothing.mem_WJ (JofK v) (v r)).2 (Smoothing.mem_IJ.2 fun _ hj => mem_JofK.1 hj r)

theorem avg_le_kl (k l : ℕ) (f1 f2 : Fq → ℝ) (h1 : ∀ t, 0 ≤ f1 t) (h2 : ∀ t, 0 ≤ f2 t) (h20 : 1 ≤ f2 0) :
    (∑ A : Ring.Mat k l, (∑ a : Fin k × Fin 256 → Fq,
        ∏ i, (Sum.elim (fun _ => f1) (fun _ => f2) i : Fq → ℝ) (((Ring.barA A)ᵀ *ᵥ a) i) - 1)) /
      (Fintype.card (Ring.Mat k l) : ℝ) ≤ avgB k l f1 f2 := by
  have h20' : 1 ≤ ∏ i, f2 ((0 : Rq) i) := by rw [Smoothing.prod_zero_eq]; exact one_le_pow₀ h20
  have hg := avg_generic_kl (k := k) (l := l) (R := Rq) (σ := Fin 256) Smoothing.WJ JofK colMapK hrange_WJK hmem_WJK
    JofK_ne_univ Smoothing.zero_mem_WJ colMapK_zero
    (fun x => ∏ i, f1 (x i)) (fun x => ∏ i, f2 (x i))
    (fun x => Finset.prod_nonneg fun i _ => h1 _) (fun x => Finset.prod_nonneg fun i _ => h2 _)
    h20'
  have hC : Fintype.card (Ring.Mat k l) = Fintype.card (Fin l → Fin k → Rq) := card_swap
  rw [lhs_eq_kl, hC]
  refine hg.trans (le_of_eq ?_)
  unfold avgB
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun J _ => ?_)
  · rw [Smoothing.prod_zero_eq, Smoothing.prod_zero_eq, ← pow_mul, ← pow_mul]
  · rw [Smoothing.SJ_eq_avg, Smoothing.SJ_eq_avg, Smoothing.card_WJ, Nat.cast_pow]

theorem blk_sq (k l : ℕ) (s1 s2 : ℝ) :
    (fun i => dualVar (blk k l s1 s2 i ^ 2)) =
      fun i => dualVar (Sum.elim (fun _ => s1 ^ 2) (fun _ => s2 ^ 2) i) := by
  funext i; rcases i with i | i <;> rfl

theorem avg_epsM_le (k l : ℕ) {s1 s2 : ℝ} (h2 : 0 < s2) :
    (∑ A : Ring.Mat k l, epsM (Ring.barA A) (fun i => dualVar (blk k l s1 s2 i ^ 2))) / (Fintype.card (Ring.Mat k l) : ℝ) ≤
      avgB k l (th (dualVar (s1 ^ 2))) (th (dualVar (s2 ^ 2))) := by
  rw [blk_sq]
  simp only [epsM_blocks]
  exact avg_le_kl k l _ _ (th_nonneg _) (th_nonneg _)
    (Smoothing.one_le_th_zero (dualVar_pos (pow_pos h2 2)))

theorem epsM_nonneg {k l : ℕ} (A : Ring.Mat k l) {s : Ix k l → ℝ} (hs : ∀ i, 0 < s i) :
    0 ≤ epsM (Ring.barA A) (fun i => dualVar (s i ^ 2)) :=
  (abs_nonneg _).trans (coset_bound (Ring.barA A) (fun i => pow_pos (hs i) 2) 0 0)

theorem Abar_eq {k l : ℕ} (A : Ring.Mat k l) (x : Ix k l → ℤ) : Abar A x = Ring.barA A *ᵥ red x := rfl

theorem mem_dualLat {k l : ℕ} (A : Ring.Mat k l) (ξ : Ix k l → ℝ) :
    ξ ∈ dualLat (Abar A) ↔ ∃ p, ξ = dualVec (Ring.barA A) p := by
  rw [Ring.barA, ← Smoothing.mem_dual_iff (matA A) ξ]
  simp only [dualLat, Set.mem_ofPred_eq, Abar_eq, mul_comm, Ring.barA]

theorem dualVec_zero {k l : ℕ} (A : Ring.Mat k l) : dualVec (Ring.barA A) (0, 0) = 0 := by
  funext i; simp [dualVec]

theorem ghat_eq {k l : ℕ} (s ξ : Ix k l → ℝ) :
    ghat s ξ = Real.exp (-(2 * Real.pi ^ 2 * ∑ i, s i ^ 2 * ξ i ^ 2)) := by
  unfold ghat; congr 1; ring

theorem eps_eq {k l : ℕ} (A : Ring.Mat k l) {s : Ix k l → ℝ} (hs : ∀ i, 0 < s i) :
    Hints.eps (Abar A) s = ENNReal.ofReal (epsM (Ring.barA A) (fun i => dualVar (s i ^ 2))) := by
  classical
  have hinj : Function.Injective (dualVec (Ring.barA A)) := Smoothing.dualVec_injective (matA A)
  set f : (Fin k × Fin 256 → Fq) × (Ix k l → ℤ) → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (ghat s (dualVec (Ring.barA A) p)) with hf
  have e1 : Hints.eps (Abar A) s = ∑' p, if p = (0, 0) then 0 else f p := by
    rw [eps_eq_indicator, ← hinj.tsum_eq]
    · refine tsum_congr fun t => ?_
      by_cases ht : t = (0, 0)
      · rw [if_pos ht, ht, dualVec_zero, Set.indicator_of_notMem (by simp)]
      · rw [if_neg ht, Set.indicator_of_mem]
        exact ⟨(mem_dualLat A _).2 ⟨t, rfl⟩, fun h => ht (hinj (h.trans (dualVec_zero A).symm))⟩
    · intro ξ hξ
      obtain ⟨p, hp⟩ := (mem_dualLat A ξ).1 (Set.mem_of_indicator_ne_zero hξ).1
      exact ⟨p, hp.symm⟩
  have hsum : ∀ a : Fin k × Fin 256 → Fq, Summable fun z : Ix k l → ℤ =>
      ghat s (dualVec (Ring.barA A) (a, z)) := fun a => by
    have := summable_ghat hs (fun i => ((((Ring.barA A)ᵀ *ᵥ a) i).val : ℝ) / q)
    refine this.congr fun z => ?_
    congr 1; funext i; simp only [dualVec]; ring
  have e2 : ∑' p, f p = ENNReal.ofReal (epsM (Ring.barA A) (fun i => dualVar (s i ^ 2)) + 1) := by
    rw [epsM_eq_dual_sum _ (fun i => pow_pos (hs i) 2), sub_add_cancel, ENNReal.tsum_prod',
      tsum_fintype, ENNReal.ofReal_sum_of_nonneg fun a _ => tsum_nonneg fun z => (Real.exp_pos _).le]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [← ghat_eq]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun z => (ghat_pos _ _).le) (hsum a)).symm
  have e3 : f (0, 0) = 1 := by
    simp only [hf, dualVec_zero, ghat]; simp
  have e4 := ENNReal.tsum_eq_add_tsum_ite (f := f) (0, 0)
  rw [e2, e3, ENNReal.ofReal_add (epsM_nonneg A hs) zero_le_one, ENNReal.ofReal_one, add_comm] at e4
  rw [e1]
  have := (ENNReal.add_right_inj ENNReal.one_ne_top).1 e4
  rw [this]
  exact tsum_congr fun p => by split_ifs <;> rfl

theorem prA_bad_le {k l : ℕ} {s : Ix k l → ℝ} (hs : ∀ i, 0 < s i) {ε a : ℝ} (hε : 0 < ε)
    (h : (∑ A : Ring.Mat k l, epsM (Ring.barA A) (fun i => dualVar (s i ^ 2))) / (Fintype.card (Ring.Mat k l) : ℝ) ≤ a * ε) :
    prA k l (fun A => ¬ Good (Abar A) s ε) ≤ ENNReal.ofReal a := by
  classical
  refine Binding.Ex_unif_ind _ ?_
  have hm := markov_generic (fun A => epsM (Ring.barA A) (fun i => dualVar (s i ^ 2)))
    (fun A => epsM_nonneg A hs) (fun A => Good (Abar A) s ε) hε (fun A hA => by
      show Hints.eps (Abar A) s ≤ ENNReal.ofReal ε
      rw [eps_eq A hs]; exact ENNReal.ofReal_le_ofReal hA) h
  convert hm

end Rime.Lemmas.GaussianHints.Good
