import Graupel.Proof.Rejection.ChaosExpBase
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
open scoped ENNReal NNReal Nat

set_option linter.unusedSectionVars false

namespace Mldsa.LawG

namespace ChaosExp

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Tn (n : ℕ) : Finset (ι → ℕ) := (range n).biUnion fun K => piAntidiag (univ : Finset ι) K

lemma disj_piAntidiag (n : ℕ) :
    Set.PairwiseDisjoint ((range n : Finset ℕ) : Set ℕ) fun K => piAntidiag (univ : Finset ι) K := by
  intro K _ K' _ hne
  refine Finset.disjoint_left.2 fun m h1 h2 => hne ?_
  rw [mem_piAntidiag] at h1 h2
  rw [← h1.1, h2.1]

lemma sum_Tn (n : ℕ) (q : (ι → ℕ) → ℝ) :
    ∑ m ∈ Tn n, q m = ∑ K ∈ range n, ∑ m ∈ piAntidiag (univ : Finset ι) K, q m :=
  Finset.sum_biUnion (disj_piAntidiag n)

lemma Tn_mono : Monotone (Tn (ι := ι)) := fun _ _ h =>
  Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.range_mono h)

lemma piFinset_sub_Tn (N : ℕ) :
    Fintype.piFinset (fun _ : ι => range N) ⊆ Tn (Fintype.card ι * N + 1) := by
  intro m hm
  rw [Fintype.mem_piFinset] at hm
  rw [Tn, Finset.mem_biUnion]
  refine ⟨∑ i, m i, mem_range.2 ?_, ?_⟩
  · have : ∑ i, m i ≤ ∑ _i : ι, N := Finset.sum_le_sum fun i _ => (mem_range.1 (hm i)).le
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
    omega
  · rw [mem_piAntidiag]
    exact ⟨rfl, fun i _ => mem_univ i⟩

lemma one_add_sum_gK (c : ℕ → ℝ) (hc : c 0 = 1) (n : ℕ) (hn : 1 ≤ n) (x : ι → ℝ) :
    1 + ∑ K ∈ range n, gK (fun k => if k = 0 then 0 else c k) K x =
      ∑ m ∈ Tn n, (∏ i, c (m i)) * Hm m x := by
  rw [sum_Tn]
  simp_rw [← one_add_gK c hc]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp [Finset.mem_range, show 0 < n by omega]

lemma tendsto_E {f : ℝ → ℝ} {c : ℕ → ℝ} (hE : Exp1 f c) :
    Tendsto (fun n => ∫ x, ((∏ i, f (x i)) - 1 - ∑ K ∈ range n,
      gK (ι := ι) (fun k => if k = 0 then 0 else c k) K x) ^ 2 ∂(gaussian ι)) atTop (𝓝 0) := by
  have hΦ := memLp_prodf (ι := ι) hE.meas hE.memLp
  have ha : ∀ m : ι → ℕ, ∫ x, (∏ i, f (x i)) * Hm m x ∂(gaussian ι) = ∏ i, c (m i) := fun m => by
    rw [integral_prod_mul_Hm]; exact Finset.prod_congr rfl fun i _ => hE.coef (m i)
  have hbes : ∀ n, ∫ x, ((∏ i, f (x i)) - ∑ m ∈ Tn n, (∏ i, c (m i)) * Hm m x) ^ 2 ∂(gaussian ι) =
      (∫ t, f t ^ 2 ∂gaussian₁) ^ Fintype.card ι - ∑ m ∈ Tn n, (∏ i, c (m i)) ^ 2 := fun n => by
    rw [integral_sub_sum_sq hΦ (fun m => ∏ i, c (m i)) ha, integral_prod_sq]
  have hmono : Monotone fun n => ∑ m ∈ Tn (ι := ι) n, (∏ i, c (m i)) ^ 2 := fun n n' h =>
    Finset.sum_le_sum_of_subset_of_nonneg (Tn_mono h) fun m _ _ => sq_nonneg _
  have hle : ∀ n, ∑ m ∈ Tn (ι := ι) n, (∏ i, c (m i)) ^ 2 ≤ (∫ t, f t ^ 2 ∂gaussian₁) ^ Fintype.card ι :=
    fun n => by
      have h1 := hbes n
      have h0 : 0 ≤ ∫ x, ((∏ i, f (x i)) - ∑ m ∈ Tn n, (∏ i, c (m i)) * Hm m x) ^ 2 ∂(gaussian ι) :=
        integral_nonneg fun _ => sq_nonneg _
      linarith
  have hbdd : BddAbove (Set.range fun n => ∑ m ∈ Tn (ι := ι) n, (∏ i, c (m i)) ^ 2) :=
    ⟨_, by rintro _ ⟨n, rfl⟩; exact hle n⟩
  have hlow : ∀ N, (∑ k ∈ range N, c k ^ 2) ^ Fintype.card ι ≤
      ∑ m ∈ Tn (ι := ι) (Fintype.card ι * N + 1), (∏ i, c (m i)) ^ 2 := fun N => by
    have e : ∑ m ∈ Fintype.piFinset (fun _ : ι => range N), (∏ i, c (m i)) ^ 2 =
        (∑ k ∈ range N, c k ^ 2) ^ Fintype.card ι := by
      simp_rw [← Finset.prod_pow]
      rw [Finset.sum_prod_piFinset (range N) (fun _ k => c k ^ 2), Finset.prod_const,
        Finset.card_univ]
    rw [← e]
    exact Finset.sum_le_sum_of_subset_of_nonneg (piFinset_sub_Tn N) fun _ _ _ => sq_nonneg _
  have hsup : (⨆ n, ∑ m ∈ Tn (ι := ι) n, (∏ i, c (m i)) ^ 2) =
      (∫ t, f t ^ 2 ∂gaussian₁) ^ Fintype.card ι := by
    refine le_antisymm (ciSup_le hle) ?_
    refine le_of_tendsto' ((hE.parseval.tendsto_sum_nat).pow (Fintype.card ι)) fun N => ?_
    exact (hlow N).trans (le_ciSup hbdd _)
  have hs := tendsto_atTop_ciSup hmono hbdd
  rw [hsup] at hs
  have hlim : Tendsto (fun n => (∫ t, f t ^ 2 ∂gaussian₁) ^ Fintype.card ι -
      ∑ m ∈ Tn (ι := ι) n, (∏ i, c (m i)) ^ 2) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := (∫ t, f t ^ 2 ∂gaussian₁) ^ Fintype.card ι)).sub hs
    rwa [sub_self] at this
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [← hbes n]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  rw [← one_add_sum_gK c hE.c0 n hn x]
  ring

end ChaosExp

end Mldsa.LawG
