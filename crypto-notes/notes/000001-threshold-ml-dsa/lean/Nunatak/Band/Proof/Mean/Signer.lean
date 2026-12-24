import Nunatak.Band.Proof.Mean.Open0
import Nunatak.Band.Proof.Mean.Open1
import Nunatak.Band.Proof.Mean.Open2
import Nunatak.Band.Proof.Mean.Open3
import Nunatak.Band.Proof.Mean.Open4
import Nunatak.Band.Proof.Mean.Open5
import Nunatak.Band.Proof.Mean.Open6
import Nunatak.Band.Proof.Mean.Stop0
import Nunatak.Band.Proof.Mean.Stop1
import Nunatak.Band.Proof.Mean.Stop2
import Nunatak.Band.Proof.Mean.Stop3
import Nunatak.Band.Proof.Mean.Stop4
import Nunatak.Band.Proof.Mean.FewOpen
import Nunatak.Band.Proof.Mean.FewStop
/-! # The means over a uniform matrix of the bounds on a signer's view

The moduli over few slots and each range of squares add at most `2^-214` to the mean, so the opened views' bound has mean at
most `8 · 2^-214` and the stopped views' bound at most `6 · 2^-214`, both under `2^-210`. -/
noncomputable section
namespace Nunatak.Band.Mean
open Finset Common Common.Regularity Common.Regularity.Windows
open scoped BigOperators

theorem openTerm (j : Fin 7) : 𝔼 A, √(Env.capC (openW j) *
    part (openLo j) (openHi j) (Env.sqZ (openW j)) (Env.sqR (openW j)) A) ≤ 1 / 2 ^ 214 := by
  fin_cases j
  exacts [Open0.term, Open1.term, Open2.term, Open3.term, Open4.term, Open5.term, Open6.term]

theorem stopTerm (j : Fin 5) : 𝔼 A, √(Env.capS (stopTh j) (stopTau j) *
    part (stopLo j) (stopHi j) Env.sqZs (Env.sqRs (stopTh j)) A) ≤ 1 / 2 ^ 214 := by
  fin_cases j
  exacts [Stop0.term, Stop1.term, Stop2.term, Stop3.term, Stop4.term]

/-- The bound on the opened views is nonnegative, and its mean over a uniform matrix is at most `2^-210`. -/
theorem meanOpen : (∀ A, 0 ≤ etaOpen A) ∧ 𝔼 A, etaOpen A ≤ 1 / 2 ^ 210 := by
  refine ⟨fun A => add_nonneg (zero_le_part shape_modZ shape_modR A)
    (sum_nonneg fun j _ => Real.sqrt_nonneg _), ?_⟩
  unfold etaOpen
  rw [expect_add_distrib, expect_sum_comm]
  have h2 : ∑ j : Fin 7, 𝔼 A, √(Env.capC (openW j) *
      part (openLo j) (openHi j) (Env.sqZ (openW j)) (Env.sqR (openW j)) A) ≤ ∑ _j : Fin 7, (1 : ℝ) / 2 ^ 214 :=
    sum_le_sum fun j _ => openTerm j
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  have h1 := fewOpen
  have : (1 : ℝ) / 2 ^ 214 + 7 * (1 / 2 ^ 214) ≤ 1 / 2 ^ 210 := by norm_num
  push_cast at h2
  linarith

/-- The bound on the stopped views is nonnegative, and its mean over a uniform matrix is at most `2^-210`. -/
theorem meanStop : (∀ A, 0 ≤ etaStop A) ∧ 𝔼 A, etaStop A ≤ 1 / 2 ^ 210 := by
  refine ⟨fun A => add_nonneg (zero_le_part shape_modZs shape_modRs A)
    (sum_nonneg fun j _ => Real.sqrt_nonneg _), ?_⟩
  unfold etaStop
  rw [expect_add_distrib, expect_sum_comm]
  have h2 : ∑ j : Fin 5, 𝔼 A, √(Env.capS (stopTh j) (stopTau j) *
      part (stopLo j) (stopHi j) Env.sqZs (Env.sqRs (stopTh j)) A) ≤ ∑ _j : Fin 5, (1 : ℝ) / 2 ^ 214 :=
    sum_le_sum fun j _ => stopTerm j
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  have h1 := fewStop
  have : (1 : ℝ) / 2 ^ 214 + 5 * (1 / 2 ^ 214) ≤ 1 / 2 ^ 210 := by norm_num
  push_cast at h2
  linarith

end Nunatak.Band.Mean
