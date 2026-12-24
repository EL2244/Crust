import Ml87.Glaze.Pingo.Relation.Proof.EquationsSpec
import Common.Oracle
import Ml87.Common.Dist
import Pingo.Coin.Statement.Rows
import Ml87.Glaze.Common.Tools.RingConj
-- A copy of `Pingo.Relation.Proof.Batch`, cut to what is used here, with no constant changed.
/-! # Inner products with a self-adjoint element -/
noncomputable section
namespace Pingo.Relation
open Finset Coin Scores Common.Negacyclic
variable {R : Type} [CommRing R]

theorem conj_whole (κ : Fin 128 → R) : conj (whole κ) = whole κ := funext fun m => by
  by_cases h0 : m = 0
  · subst h0; rfl
  have hv : (-m).val = 256 - m.val := by rw [Fin.val_neg, if_neg h0]
  have hm : m.val ≠ 0 := fun e => h0 (Fin.ext e)
  have := m.2
  rw [conj, if_neg h0]
  unfold whole
  by_cases h1 : m.val < 128
  · rw [dif_neg (by omega), dif_pos (by omega), dif_pos h1, neg_neg]
    congr 1; exact Fin.ext (by simp only [hv]; omega)
  by_cases h2 : 128 < m.val
  · rw [dif_pos (by omega), dif_neg h1, dif_pos h2]
    congr 2; exact Fin.ext hv
  · rw [dif_neg (by omega), dif_neg (by omega), dif_neg h1, dif_neg h2, neg_zero]

/-- An inner product of a self-adjoint element with the element of 128 coefficients. -/
theorem dot_whole (κ : Fin 128 → R) {g : Fin 256 → R} (hg : conj g = g) :
    ∑ k, whole κ k * g k = ∑ t : Fin 128, κ t * ((if t = 0 then 1 else 2) * g (t.castLE (by omega))) := by
  have neg {k : Fin 256} (hk : k ≠ 0) : g (-k) = -g k := by
    have := congrFun hg k; rw [conj, if_neg hk] at this; rw [← this, neg_neg]
  have split : ∑ k, whole κ k * g k = ∑ t : Fin 128, whole κ (t.castAdd 128) * g (t.castAdd 128) +
      ∑ t : Fin 128, whole κ (t.natAdd 128) * g (t.natAdd 128) := Fin.sum_univ_add (a := 128) (b := 128) _
  rw [split, ← Equiv.sum_comp (Equiv.neg (Fin 128)) fun t => whole κ (t.natAdd 128) * g (t.natAdd 128), ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  have lo : whole κ (t.castAdd 128) = κ t := by unfold whole; rw [dif_pos (by simp)]; rfl
  have same : (t.castAdd 128 : Fin 256) = t.castLE (by omega) := rfl
  rw [lo, Equiv.neg_apply]
  by_cases h0 : t = 0
  · subst h0
    have : whole κ ((-0 : Fin 128).natAdd 128) = 0 := by unfold whole; rw [dif_neg (by decide), dif_neg (by decide)]
    rw [this, if_pos rfl, same]; ring
  · have hv : (-t).val = 128 - t.val := by rw [Fin.val_neg, if_neg h0]
    have hm : t.val ≠ 0 := fun e => h0 (Fin.ext e)
    have ht := t.2
    have k0 : (t.castLE (by omega) : Fin 256) ≠ 0 := fun e => hm (congrArg Fin.val e)
    have up : ((-t).natAdd 128 : Fin 256) = -(t.castLE (by omega) : Fin 256) := Fin.ext (by
      rw [Fin.val_neg, if_neg k0]; simp only [Fin.val_natAdd, hv, Fin.val_castLE]; omega)
    have hw := congrFun (conj_whole κ) (t.castLE (by omega))
    rw [conj, if_neg k0, ← same, lo, same] at hw
    rw [up, neg k0, if_neg h0, same, ← hw]; ring

end Pingo.Relation
