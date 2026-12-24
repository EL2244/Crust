import MoulinTracked.Proof.Signs.MhE2

open MeasureTheory ProbabilityTheory Matrix Finset Filter Topology MvPolynomial
open scoped Nat NNReal ENNReal

set_option linter.unusedSectionVars false

namespace MoulinTracked.Proof.Signs

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad Moulin.Proof.Renyi.Ad.PrimP

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ξ : Type} [Fintype Ξ]

lemma rem_orth (S : Src Ξ ι) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) {Ks : Finset ℕ} {K : ℕ} (hK : K ∈ Ks)
    (r : MP ι) (hr : r.IsHomogeneous K) :
    ∫ u, (S.F ρ u - ∑ K' ∈ Ks, wick (projK S ρ K') u) * wick r u ∂(γ ι) = 0 := by
  have tF : Tame (S.F ρ) := tame_srcF S hρ.le hρ1
  have e : ∀ u, (S.F ρ u - ∑ K' ∈ Ks, wick (projK S ρ K') u) * wick r u =
      (S.F ρ u - wick (projK S ρ K) u) * wick r u -
        ∑ K' ∈ Ks.erase K, wick (projK S ρ K') u * wick r u := fun u => by
    rw [← Finset.add_sum_erase Ks _ hK, ← Finset.sum_mul]
    ring
  simp only [e]
  rw [integral_sub ((tF.sub (tame_wick _)).mul (tame_wick _)).integrable
    (Tame.sum _ fun K' _ => (tame_wick _).mul (tame_wick _)).integrable,
    integral_finsetSum _ fun K' _ => ((tame_wick _).mul (tame_wick _)).integrable,
    projK_chaos S hρ hρ1 K r hr,
    sum_eq_zero fun K' hK' => projK_orth S ρ (Finset.ne_of_mem_erase hK') r hr]
  simp

lemma sum_hom_sq (T : Finset ℕ) (r : ℕ → MP ι) (hr : ∀ K ∈ T, (r K).IsHomogeneous K) :
    ∫ u, (∑ K ∈ T, wick (r K) u) ^ 2 ∂(γ ι) = ∑ K ∈ T, ∫ u, wick (r K) u ^ 2 ∂(γ ι) := by
  have e : ∀ u, (∑ K ∈ T, wick (r K) u) ^ 2 = ∑ K ∈ T, ∑ K' ∈ T, wick (r K) u * wick (r K') u :=
    fun u => by rw [_root_.sq, sum_mul_sum]
  simp only [e]
  rw [integral_finsetSum _ fun K _ =>
    (Tame.sum _ fun K' _ => (tame_wick _).mul (tame_wick _)).integrable]
  refine sum_congr rfl fun K hK => ?_
  rw [integral_finsetSum _ fun K' _ => ((tame_wick _).mul (tame_wick _)).integrable,
    sum_eq_single_of_mem K hK fun K' hK' hne => by
      rw [(wickS0 ι).inner, alg.orth_deg K K' _ _ (hr K hK) (hr K' hK') hne.symm]]
  simp only [_root_.sq]

theorem hNA_split (S : Src Ξ ι) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (T : Finset ℕ) (h0 : 0 ∉ T)
    (q : ℕ → MP ι) (hq : ∀ K ∈ T, (q K).IsHomogeneous K) :
    ∫ u, (S.F ρ u - 1 - ∑ K ∈ T, wick (q K) u) ^ 2 ∂(γ ι) =
      ∑ K ∈ T, ∫ u, wick (projK S ρ K - q K) u ^ 2 ∂(γ ι) +
        ∑' K : {K // K ∉ insert 0 T}, ∫ u, wick (projK S ρ K) u ^ 2 ∂(γ ι) := by
  have hr : ∀ K ∈ T, (projK S ρ K - q K).IsHomogeneous K := fun K hK =>
    (projK_hom S ρ K).sub (hq K hK)
  set R : (ι → ℝ) → ℝ := fun u => S.F ρ u - ∑ K ∈ insert 0 T, wick (projK S ρ K) u with hR
  have tR : Tame R := (tame_srcF S hρ.le hρ1).sub (Tame.sum _ fun K _ => tame_wick _)
  have tE : Tame fun u => ∑ K ∈ T, wick (projK S ρ K - q K) u := Tame.sum _ fun K _ => tame_wick _
  have e : ∀ u, (S.F ρ u - 1 - ∑ K ∈ T, wick (q K) u) ^ 2 =
      R u ^ 2 + 2 * ∑ K ∈ T, R u * wick (projK S ρ K - q K) u +
        (∑ K ∈ T, wick (projK S ρ K - q K) u) ^ 2 := fun u => by
    have e1 : S.F ρ u - 1 - ∑ K ∈ T, wick (q K) u = R u + ∑ K ∈ T, wick (projK S ρ K - q K) u := by
      simp only [hR, sum_insert h0, wick_projK_zero, (wickS0 ι).sub, sum_sub_distrib]
      ring
    rw [e1, ← mul_sum]
    ring
  simp only [e]
  have i2 : Tame fun u => ∑ K ∈ T, R u * wick (projK S ρ K - q K) u :=
    Tame.sum _ fun K _ => tR.mul (tame_wick _)
  rw [integral_add ((tR.pow 2).add (i2.const_mul 2)).integrable (tE.pow 2).integrable,
    integral_add (tR.pow 2).integrable (i2.const_mul 2).integrable, integral_const_mul,
    integral_finsetSum _ fun K _ => (tR.mul (tame_wick _)).integrable,
    sum_eq_zero fun K hK => rem_orth S hρ hρ1 (mem_insert_of_mem hK) _ (hr K hK),
    sum_hom_sq T _ hr, rem_tail S hρ hρ1]
  ring

lemma tsum_out_le (f b : ℕ → ℝ) (T : Finset ℕ) {B : ℝ} (hf : ∀ K, 0 ≤ f K) (hb : ∀ K ∉ T, f K ≤ b K)
    (hB : ∀ s : Finset ℕ, (∀ K ∈ s, K ∉ T) → ∑ K ∈ s, b K ≤ B) :
    ∑' K : {K // K ∉ T}, f K ≤ B := by
  refine Real.tsum_le_of_sum_le (fun K => hf K.1) fun s => ?_
  calc ∑ K ∈ s, f K.1 ≤ ∑ K ∈ s, b K.1 := sum_le_sum fun K _ => hb K.1 K.2
    _ = ∑ K ∈ s.map (Function.Embedding.subtype _), b K := by rw [sum_map]; rfl
    _ ≤ B := hB _ fun K hK => by
        obtain ⟨K', -, rfl⟩ := mem_map.1 hK
        exact K'.2

end MoulinTracked.Proof.Signs
