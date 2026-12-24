import Ml87.Glaze.Common.Smoothing.Proof.Negacyclic
import Rime.Proof.Lemmas.Fips
-- A copy of `Rime.Proof.Lemmas.Gadget.Fresh`, cut to what is used here, with no constant changed.
open Common Common.Smoothing Mldsa

open Matrix Finset Polynomial

namespace Rime.Lemmas.GadgetBinding.Fresh

instance : Fact Common.q.Prime := ⟨by norm_num [Common.q]⟩

theorem rank_nega_ge (D : Fin 256 → ℤ) (hD : D ≠ 0) (s j : ℕ) (hs : ∑ k, D k ^ 2 ≤ s)
    (hj : s ^ 256 < Common.q ^ (2 * (j + 1))) :
    256 - j ≤ (nega (fun i => (D i : Fq))).rank := by
  have h1 := pow_corank_le_det Common.q (nega D) (det_nega_ne_zero D hD)
  rw [nega_map, Fintype.card_fin] at h1
  simp only [eq_intCast] at h1
  have h2 := det_nega_sq_le D
  have h3 : (nega D).det ^ 2 ≤ (s : ℤ) ^ 256 :=
    h2.trans (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hs _)
  have h4 : (nega D).det.natAbs ^ 2 ≤ s ^ 256 := by
    have : (((nega D).det.natAbs ^ 2 : ℕ) : ℤ) ≤ ((s ^ 256 : ℕ) : ℤ) := by
      push_cast; rw [sq_abs]; exact h3
    exact_mod_cast this
  by_contra hlt
  have h5 : Common.q ^ (j + 1) ≤ (nega D).det.natAbs :=
    (Nat.pow_le_pow_right (by norm_num [Common.q]) (by omega)).trans h1
  have h6 : Common.q ^ (2 * (j + 1)) ≤ s ^ 256 := by
    rw [mul_comm, pow_mul]
    exact (Nat.pow_le_pow_left h5 2).trans h4
  omega

end Rime.Lemmas.GadgetBinding.Fresh
