import Ml87.Glaze.Rime.Proof.Lemmas.Hybrids.Rg2D1
-- A copy of `Rime.Proof.Lemmas.Hybrids.Rg2D2`, cut to what is used here, with no constant changed.
open Common.Smoothing

namespace Rime.Lemmas.Hybrids.Rg2D
open Real Finset Matrix
open Common (Fq)
open Common.Smoothing (Rq Mat nega rmul)
open Rime.Lemmas.Smoothing

theorem cj_mem_of_orth (J : Finset (Fin 256)) (b : Rq) (h : ∀ x ∈ Smoothing.IJ J, ∑ i, x i * b i = 0) :
    cj b ∈ Smoothing.IJ Jᶜ := by
  rw [Smoothing.mem_IJ]
  intro j' hj'
  have hj'' : j' ∉ J := Finset.mem_compl.1 hj'
  obtain ⟨e, he⟩ := slots_bijective.2 (Pi.single j' 1)
  have heJ : e ∈ Smoothing.IJ J := by
    rw [Smoothing.mem_IJ]
    intro j hj
    rw [he]
    have : j ≠ j' := fun hh => hj'' (hh ▸ hj)
    simp [Pi.single_apply, this]
  have h0 := h e heJ
  have h1 : rmul (cj b) e 0 = 0 := by
    rw [rmul_zero_coeff, cj_cj]
    rw [← h0]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h2 := sum_slots (rmul (cj b) e)
  rw [h1, mul_zero, Smoothing.slots_rmul] at h2
  simp only [Pi.mul_apply, he] at h2
  rw [Finset.sum_eq_single j'] at h2
  · simpa using h2
  · intro j _ hj; simp [Pi.single_apply, hj]
  · simp

end Rime.Lemmas.Hybrids.Rg2D
