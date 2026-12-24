import Moulin.Proof.Renyi.ChaosExpPars
import Moulin.Proof.Renyi.HermMehlerAll

open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology
open scoped Nat NNReal ENNReal

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Signs

open Moulin.Proof.Renyi Moulin.Proof.Renyi.ChaosExp

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma memLp_h2 (k : ℕ) : MemLp (h k) 2 γ1 := by
  have := (herm_hmem k 2).2
  simpa using this

lemma bessel1 {f : ℝ → ℝ} (hf : MemLp f 2 γ1) (a : ℕ → ℝ) (ha : ∀ k, ∫ y, f y * h k y ∂γ1 = a k)
    (s : Finset ℕ) :
    ∫ y, (f y - ∑ k ∈ s, a k * h k y) ^ 2 ∂γ1 = ∫ y, f y ^ 2 ∂γ1 - ∑ k ∈ s, a k ^ 2 := by
  have hH := memLp_h2
  have ho : ∀ j k : ℕ, ∫ x, h j x * h k x ∂γ1 = if j = k then 1 else 0 := herm_ortho
  have hQ : MemLp (fun x => ∑ m ∈ s, a m * h m x) 2 γ1 :=
    memLp_finsetSum s fun m _ => (hH m).const_mul (a m)
  have i1 : Integrable (fun x => f x ^ 2) γ1 := hf.integrable_sq
  have i2 : Integrable (fun x => f x * ∑ m ∈ s, a m * h m x) γ1 := hf.integrable_mul hQ
  have i3 : Integrable (fun x => (∑ m ∈ s, a m * h m x) ^ 2) γ1 := hQ.integrable_sq
  have e1 : ∫ x, f x * ∑ m ∈ s, a m * h m x ∂γ1 = ∑ m ∈ s, a m ^ 2 := by
    have : ∀ x, f x * ∑ m ∈ s, a m * h m x = ∑ m ∈ s, a m * (f x * h m x) := fun x => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by ring
    simp_rw [this]
    have hi : ∀ m ∈ s, Integrable (fun x => a m * (f x * h m x)) γ1 :=
      fun m _ => (hf.integrable_mul (hH m)).const_mul (a m)
    rw [integral_finsetSum s hi]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_const_mul, ha, _root_.sq]
  have e2 : ∫ x, (∑ m ∈ s, a m * h m x) ^ 2 ∂γ1 = ∑ m ∈ s, a m ^ 2 := by
    have : ∀ x, (∑ m ∈ s, a m * h m x) ^ 2 =
        ∑ m ∈ s, ∑ m' ∈ s, (a m * a m') * (h m x * h m' x) := fun x => by
      rw [_root_.sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun m' _ => by ring
    simp_rw [this]
    have hi : ∀ m ∈ s, ∀ m' ∈ s, Integrable (fun x => a m * a m' * (h m x * h m' x)) γ1 :=
      fun m _ m' _ => ((hH m).integrable_mul (hH m')).const_mul _
    have hi2 : ∀ m ∈ s, Integrable (fun x => ∑ m' ∈ s, a m * a m' * (h m x * h m' x)) γ1 :=
      fun m hm => integrable_finsetSum s (hi m hm)
    rw [integral_finsetSum s hi2]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [integral_finsetSum s (hi m hm)]
    simp_rw [integral_const_mul, ho]
    simp [Finset.sum_ite_eq, hm, _root_.sq]
  have e3 : ∀ x, (f x - ∑ m ∈ s, a m * h m x) ^ 2 =
      f x ^ 2 - 2 * (f x * ∑ m ∈ s, a m * h m x) + (∑ m ∈ s, a m * h m x) ^ 2 := fun x => by
    ring
  simp_rw [e3]
  have i4 : Integrable (fun x => 2 * (f x * ∑ m ∈ s, a m * h m x)) γ1 := i2.const_mul 2
  have i5 : Integrable (fun x => f x ^ 2 - 2 * (f x * ∑ m ∈ s, a m * h m x)) γ1 := i1.sub i4
  rw [integral_add i5 i3, integral_sub i1 i4, integral_const_mul, e1, e2]
  ring

lemma mehler_parseval {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) (τ : ℝ) :
    HasSum (fun k => (ρ ^ k * h k τ) ^ 2) (∫ y, mehler ρ y τ ^ 2 ∂γ1) := by
  obtain ⟨hm, ht⟩ := herm_mehlerl2 ρ τ h0 h1
  have hb := fun n => bessel1 hm (fun k => ρ ^ k * h k τ) (fun k => herm_mehlerint ρ τ k h0 h1)
    (range n)
  have ht' : Tendsto (fun n => ∫ y, mehler ρ y τ ^ 2 ∂γ1 - ∑ k ∈ range n, (ρ ^ k * h k τ) ^ 2)
      atTop (𝓝 0) := by
    refine ht.congr fun n => ?_
    rw [← hb n]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    congr 2
    exact sum_congr rfl fun k _ => by ring
  rw [hasSum_iff_tendsto_nat_of_nonneg fun k => sq_nonneg _]
  have := (tendsto_const_nhds (x := ∫ y, mehler ρ y τ ^ 2 ∂γ1)).sub ht'
  simpa using this

lemma memLp_prodI {f : ι → ℝ → ℝ} (hm : ∀ i, Measurable (f i)) (hf : ∀ i, MemLp (f i) 2 γ1) :
    MemLp (fun x : ι → ℝ => ∏ i, f i (x i)) 2 (γ ι) := by
  rw [memLp_two_iff_integrable_sq (measurable_prod_coord hm).aestronglyMeasurable]
  simp_rw [← Finset.prod_pow]
  exact Integrable.fintype_prod (f := fun i t => f i t ^ 2) fun i => (hf i).integrable_sq

theorem tendsto_prodI {f : ι → ℝ → ℝ} {c : ι → ℕ → ℝ} (hm : ∀ i, Measurable (f i))
    (hf : ∀ i, MemLp (f i) 2 γ1) (hc : ∀ i k, ∫ t, f i t * h k t ∂γ1 = c i k)
    (hp : ∀ i, HasSum (fun k => c i k ^ 2) (∫ t, f i t ^ 2 ∂γ1)) :
    Tendsto (fun n => ∫ x, ((∏ i, f i (x i)) - ∑ m ∈ Tn n, (∏ i, c i (m i)) * Hm m x) ^ 2 ∂(γ ι))
      atTop (𝓝 0) := by
  have hΦ := memLp_prodI hm hf
  have ha : ∀ m : ι → ℕ, ∫ x, (∏ i, f i (x i)) * Hm m x ∂(γ ι) = ∏ i, c i (m i) := fun m => by
    have e : ∀ x : ι → ℝ, (∏ i, f i (x i)) * Hm m x = ∏ i, (f i (x i) * h (m i) (x i)) := fun x => by
      simp only [Hm, Finset.prod_mul_distrib]
    simp_rw [e]
    rw [γ, integral_fintype_prod_eq_prod (f := fun i t => f i t * h (m i) t)]
    exact prod_congr rfl fun i _ => hc i (m i)
  set L := ∏ i, ∫ t, f i t ^ 2 ∂γ1 with hL
  have hsq : ∫ x, (∏ i, f i (x i)) ^ 2 ∂(γ ι) = L := by
    simp_rw [← Finset.prod_pow]
    rw [γ, integral_fintype_prod_eq_prod (f := fun i t => f i t ^ 2)]
  have hbes : ∀ n, ∫ x, ((∏ i, f i (x i)) - ∑ m ∈ Tn n, (∏ i, c i (m i)) * Hm m x) ^ 2 ∂(γ ι) =
      L - ∑ m ∈ Tn n, (∏ i, c i (m i)) ^ 2 := fun n => by
    rw [integral_sub_sum_sq hΦ (fun m => ∏ i, c i (m i)) ha, hsq]
  have hmono : Monotone fun n => ∑ m ∈ Tn (ι := ι) n, (∏ i, c i (m i)) ^ 2 := fun n n' h =>
    Finset.sum_le_sum_of_subset_of_nonneg (Tn_mono h) fun m _ _ => sq_nonneg _
  have hle : ∀ n, ∑ m ∈ Tn (ι := ι) n, (∏ i, c i (m i)) ^ 2 ≤ L := fun n => by
    have h1 := hbes n
    have h0 : 0 ≤ ∫ x, ((∏ i, f i (x i)) - ∑ m ∈ Tn n, (∏ i, c i (m i)) * Hm m x) ^ 2 ∂(γ ι) :=
      integral_nonneg fun _ => sq_nonneg _
    linarith
  have hbdd : BddAbove (Set.range fun n => ∑ m ∈ Tn (ι := ι) n, (∏ i, c i (m i)) ^ 2) :=
    ⟨_, by rintro _ ⟨n, rfl⟩; exact hle n⟩
  have hlow : ∀ N, ∏ i, ∑ k ∈ range N, c i k ^ 2 ≤
      ∑ m ∈ Tn (ι := ι) (Fintype.card ι * N + 1), (∏ i, c i (m i)) ^ 2 := fun N => by
    have e : ∑ m ∈ Fintype.piFinset (fun _ : ι => range N), (∏ i, c i (m i)) ^ 2 =
        ∏ i, ∑ k ∈ range N, c i k ^ 2 := by
      simp_rw [← Finset.prod_pow]
      rw [Finset.sum_prod_piFinset (range N) (fun i k => c i k ^ 2)]
    rw [← e]
    exact Finset.sum_le_sum_of_subset_of_nonneg (piFinset_sub_Tn N) fun _ _ _ => sq_nonneg _
  have hsup : (⨆ n, ∑ m ∈ Tn (ι := ι) n, (∏ i, c i (m i)) ^ 2) = L := by
    refine le_antisymm (ciSup_le hle) ?_
    refine le_of_tendsto' (tendsto_finsetProd univ fun i _ => (hp i).tendsto_sum_nat) fun N => ?_
    exact (hlow N).trans (le_ciSup hbdd _)
  have hs := tendsto_atTop_ciSup hmono hbdd
  rw [hsup] at hs
  have hlim := (tendsto_const_nhds (x := L)).sub hs
  rw [sub_self] at hlim
  exact hlim.congr fun n => (hbes n).symm

end MoulinTracked.Proof.Signs
