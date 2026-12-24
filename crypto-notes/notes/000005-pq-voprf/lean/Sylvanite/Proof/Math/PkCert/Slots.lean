import Sylvanite.Proof.Math.PkCert.Gram
import Sylvanite.Spec.Lemmas.Math.PkCert.SlotsMore
import Sylvanite.Proof.Defs.Lemmas.Eqns.Math.PkCert.Slots
/-!
# From the NTT-slot constraints to the coefficients of the Gram element

Slot `k < N` is evaluation at `ψ^(2k+1)`, `ψ` a primitive `2N`-th root of unity in a field; slot
`N - 1 - k` is its conjugate.
-/

namespace Sylvanite.Math.PkCert
open Sylvanite.Neg Finset
variable {F : Type} [Field F] {N h : ℕ} [NeZero N] {ι : Type} [Fintype ι] {ψ : F}

theorem cf_selfConj (hN : N = 2 * h) (g : ℕ → F) {j : ℕ} (hj : j < h) :
    cf (selfConj N h g) j = g j := by
  rw [cf_selfConj' hN g (by omega), if_pos hj]

/-- Spectral groups: the `h` paired-slot constraints force `g` to be the Gram coefficients. -/
theorem cf_gram_of_pairSum {n : ℕ} (hψ : IsPrimitiveRoot ψ (2 * N)) (hn : N = 2 ^ n)
    (hN : N = 2 * h) (P : ι → Neg F N) (g : ℕ → F)
    (hg : ∀ c < h, pairSum hψ n P c = g 0 + ∑ j ∈ Ico 1 h,
      (nttPoint n ψ c ^ j + (nttPoint n ψ c)⁻¹ ^ j) * g j) :
    ∀ j < h, g j = cf (gram P) j := by
  have key : ∀ k < N, slotEval hψ k (selfConj N h g) = g 0 + ∑ j ∈ Ico 1 h,
      ((ψ ^ (2 * k + 1)) ^ j + (ψ ^ (2 * k + 1))⁻¹ ^ j) * g j := fun k hk => by
    rw [slotEval_selfConj hψ hN g hk, inv_eq_of_mul_eq_one_right (slot_mul_rev hψ hk)]
    simp only [mul_comm]
  have hb : ∀ c, brv n c < N := fun c => hn ▸ brv_lt n c
  have h1 : ∀ c < h, hat hψ n c (selfConj N h g) = pairSum hψ n P c := fun c hc => by
    rw [hg c hc, key _ (hb c)]; rfl
  have h2 : selfConj N h g = gram P := by
    refine eq_of_slotEval hψ fun k hk => ?_
    obtain ⟨c, hc, rfl⟩ := mem_image.1 ((image_brv n).symm ▸ mem_range.2 (hn ▸ hk))
    have hc' : c < N := hn ▸ mem_range.1 hc
    rw [← pairSum_eq hψ hn P hc']
    by_cases hch : c < h
    · exact h1 c hch
    · rw [← pairSum_rev hψ n P hc', ← h1 _ (by omega), hat, slotEval_selfConj hψ hN g (hb _),
        slotEval_selfConj hψ hN g (hb _)]
      have e : brv n (N - 1 - c) = N - 1 - brv n c := by subst hn; exact brv_rev n hc'
      rw [e, show N - 1 - (N - 1 - brv n c) = brv n c by have := hb c; omega]
      simp only [add_comm]
  intro j hj
  rw [← h2, cf_selfConj hN g hj]

end Sylvanite.Math.PkCert
