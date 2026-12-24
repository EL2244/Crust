import Ml87.Glaze.Rime.Proof.Lemmas.Hybrids.Rg2D2
import Ml87.Glaze.Rime.Proof.Lemmas.Smoothing.Ideal
-- A copy of `Rime.Proof.Lemmas.Hybrids.Rg2D3`, cut to what is used here, with no constant changed.
open Common Common.Smoothing

namespace Rime.Lemmas.Hybrids.Rg2D
open Real Finset Matrix
open Common (Fq)
open Common.Smoothing (Rq Mat nega rmul)
open Rime.Lemmas.Smoothing

section gen
variable {α : Type*} [Fintype α]

theorem sum_mul_ite (P : α → Prop) [DecidablePred P] (g : α → ℝ) (C : ℝ) :
    ∑ b, g b * (if P b then C else 0) = C * ∑ b ∈ univ.filter P, g b := by
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> ring

theorem sum_filter_le_of_inv (P R : α → Prop) [DecidablePred P] [DecidablePred R] (c : α → α)
    (hc : ∀ b, c (c b) = b) (hPR : ∀ b, P b → R (c b)) (f : α → ℝ) (hf0 : ∀ b, 0 ≤ f b)
    (hf : ∀ b, f (c b) = f b) :
    ∑ b ∈ univ.filter P, f b ≤ ∑ y ∈ univ.filter R, f y := by
  classical
  have hinj : Function.Injective c := fun a b h => by rw [← hc a, h, hc b]
  calc ∑ b ∈ univ.filter P, f b = ∑ b ∈ univ.filter P, f (c b) :=
        Finset.sum_congr rfl fun b _ => (hf b).symm
    _ = ∑ y ∈ (univ.filter P).image c, f y := (Finset.sum_image fun a _ b _ h => hinj h).symm
    _ ≤ ∑ y ∈ univ.filter R, f y := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => hf0 y
        intro y hy
        obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hPR b (Finset.mem_filter.1 hb).2⟩
end gen

open Classical in
theorem orthW_eq (J : Finset (Fin 256)) (b : Rq) :
    Smoothing.orthW (Smoothing.IJ J) b = if (∀ x ∈ Smoothing.IJ J, ∑ i, x i * b i = 0) then (q : ℝ) ^ (256 - #J) else 0 := by
  unfold Smoothing.orthW
  split_ifs
  · exact_mod_cast Smoothing.card_IJ J
  · rfl

set_option maxRecDepth 100000 in
theorem SJ_dual_le {v : ℝ} (hv : 0 < v) (J : Finset (Fin 256)) :
    Smoothing.SJ (th (dualVar v)) J ≤ (q : ℝ) ^ (256 - #J) / (2 * π * v) ^ 128 * Smoothing.SJ (th v) Jᶜ := by
  classical
  have hu := dualVar_pos hv
  have hdd := dualVar_dualVar hv
  have hpv : 0 < 2 * π * v := by positivity
  have hs : √(2 * π * v) ^ 256 = (2 * π * v) ^ 128 := by
    rw [show √(2 * π * v) ^ 256 = (√(2 * π * v) ^ 2) ^ 128 by ring, Real.sq_sqrt hpv.le]
  have hcoef : ∀ b : Rq, ∏ i, coef (dualVar v) (b i) = (∏ i, th v (b i)) / (2 * π * v) ^ 128 := by
    intro b
    unfold coef
    rw [hdd, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hs]
  have hP : Smoothing.SJ (th (dualVar v)) J = (q : ℝ) ^ (256 - #J) *
      ∑ b ∈ univ.filter (fun b : Rq => ∀ x ∈ Smoothing.IJ J, ∑ i, x i * b i = 0),
        (∏ i, th v (b i)) / (2 * π * v) ^ 128 := by
    unfold Smoothing.SJ
    rw [Smoothing.subSum_zero hu]
    simp_rw [orthW_eq J, hcoef]
    exact sum_mul_ite _ _ _
  have hle := sum_filter_le_of_inv (fun b : Rq => ∀ x ∈ Smoothing.IJ J, ∑ i, x i * b i = 0) (fun y => y ∈ Smoothing.IJ Jᶜ)
    cj cj_cj (fun b hb => cj_mem_of_orth J b hb) (fun b => ∏ i, th v (b i))
    (fun b => Finset.prod_nonneg fun i _ => th_nonneg _ _) (fun b => prod_th_cj v b)
  have hSJ : Smoothing.SJ (th v) Jᶜ = ∑ y ∈ univ.filter (fun y : Rq => y ∈ Smoothing.IJ Jᶜ), ∏ i, th v (y i) := by
    unfold Smoothing.SJ Smoothing.subSum
    simp only [Pi.zero_apply, add_zero]
  rw [hP, hSJ, ← Finset.sum_div, mul_div_assoc', div_mul_eq_mul_div]
  gcongr

theorem SJ_dual_le_ii {v T r2 : ℝ} (hv : 0 < v) (hT : 1 ≤ T) (hr : 0 ≤ r2) (J : Finset (Fin 256))
    (hJ : r2 ^ 256 ≤ (q : ℝ) ^ (2 * (256 - #J)))
    (hK : T ^ 128 * exp (-(r2 * (1 - 1 / T) / (2 * v))) < 1) :
    Smoothing.SJ (th (dualVar v)) J ≤
                (q : ℝ) ^ (256 - #J) / (2 * π * v) ^ 128 / (1 - T ^ 128 * exp (-(r2 * (1 - 1 / T) / (2 * v)))) := by
  have hc : #Jᶜ = 256 - #J := by rw [Finset.card_compl, Fintype.card_fin]
  have hii := SJ_le_ii hv hT hr Jᶜ (by rw [hc]; exact hJ)
  set K := T ^ 128 * exp (-(r2 * (1 - 1 / T) / (2 * v)))
  have h1K : 0 < 1 - K := by linarith
  have hS : Smoothing.SJ (th v) Jᶜ ≤ 1 / (1 - K) := by
    rw [le_div_iff₀ h1K]
    nlinarith
  refine (SJ_dual_le hv J).trans ?_
  have hpos : 0 ≤ (q : ℝ) ^ (256 - #J) / (2 * π * v) ^ 128 := by positivity
  calc (q : ℝ) ^ (256 - #J) / (2 * π * v) ^ 128 * Smoothing.SJ (th v) Jᶜ
      ≤ (q : ℝ) ^ (256 - #J) / (2 * π * v) ^ 128 * (1 / (1 - K)) := mul_le_mul_of_nonneg_left hS hpos
    _ = _ := by rw [mul_one_div]

end Rime.Lemmas.Hybrids.Rg2D
