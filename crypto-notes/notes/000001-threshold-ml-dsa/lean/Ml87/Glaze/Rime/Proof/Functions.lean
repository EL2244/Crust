import Ml87.Glaze.Rime.Model.Functions
-- A copy of `Rime.Proof.Functions`, cut to what is used here, with no constant changed.
namespace Rime
open Finset Function
open Common (q Fq Vec Mat Pair unif)
variable {n : ℕ}

theorem unif_map_equiv {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α ≃ β) :
    (unif α).map e = unif β := by
  classical
  ext b
  rw [PMF.map_apply, tsum_eq_single (e.symm b) fun a ha => if_neg fun h => ha (by rw [h, e.symm_apply_apply])]
  simp [PMF.uniformOfFintype_apply, Fintype.card_congr e]
theorem unif_map_invol {α : Type} [Fintype α] [Nonempty α] {f : α → α} (h : Involutive f) : (unif α).map f = unif α :=
  unif_map_equiv h.toPerm

end Rime
