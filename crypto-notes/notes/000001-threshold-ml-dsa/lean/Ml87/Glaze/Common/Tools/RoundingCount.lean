import Ml87.Glaze.Common.Tools.Rounding
import Ml87.Glaze.Common.Tools.Mean
import Common.Laws
-- A copy of `Common.Tools.RoundingCount`, cut to what is used here, with no constant changed.
/-! # Counts for rounding, and masses of images -/
noncomputable section
namespace Common
open Classical Finset Function
open scoped ENNReal
variable {n : ℕ}

/-- At most `16 m` values have a low part among the `m` integers from `a`. -/
theorem encard_low_mem (a : ℤ) (m : ℕ) :
    {r : Fq | a ≤ (decompose r).2 ∧ (decompose r).2 < a + m}.encard ≤ (16 * m : ℕ) := by
  let f : ZMod 16 × Fin m → Fq := fun x => 523776 * (x.1.val : Fq) + ((a + x.2.val : ℤ) : Fq)
  have sub : {r : Fq | a ≤ (decompose r).2 ∧ (decompose r).2 < a + m} ⊆ Set.range f := fun r hr =>
    ⟨(useHint false r, ⟨((decompose r).2 - a).toNat, by have := hr.1; have := hr.2; omega⟩), by
      have e : a + (((decompose r).2 - a).toNat : ℤ) = (decompose r).2 := by have := hr.1; omega
      simp only [f, e]; exact (high_add_low r).symm⟩
  refine (Set.encard_le_encard sub).trans ?_
  rw [← Set.image_univ]
  refine (Set.encard_image_le _ _).trans ?_
  rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_prod, ZMod.card, Fintype.card_fin]
/-- A uniform value fails the test `|LowBits(r)| < γ₂ - β` with chance at most `32 (β + 1)/q`. -/
theorem low_large (β : ℕ) : mean (unif Fq) (fun r => ind ¬ (decompose r).2.natAbs + β < 261888) ≤ (32 * (β + 1) : ℕ) / q := by
  have h1 := mean_unif_set _ _ (encard_low_mem (261888 - β) (β + 1))
  have h2 := mean_unif_set _ _ (encard_low_mem (-261888) (β + 1))
  rw [ZMod.card] at h1 h2
  refine le_trans (mean_mono _ fun r _ => ind_mono fun ne => ?_) ((mean_ind_or_le _ _ _).trans ((add_le_add h1 h2).trans_eq ?_))
  · have := abs_le.1 (abs_low_le r)
    simp only [Set.mem_ofPred_eq]; omega
  · rw [← ENNReal.add_div, ← Nat.cast_add]; congr 2; ring

/-! ## Mass of an image with a unique preimage -/
/-- The mass of an image with one preimage. -/
theorem map_apply_of_unique {α β : Type} (p : PMF α) (f : α → β) {a : α} {b : β} (h : f a = b) (u : ∀ x, f x = b → x = a) :
    p.map f b = p a := by
  rw [PMF.map_apply, tsum_eq_single a fun x hx => if_neg fun e => hx (u x e.symm), if_pos h.symm]
end Common
