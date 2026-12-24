import Common.Prog
namespace Graupel.Proof.Hops
open Finset Function
open Common (unif)

theorem unif_map_equiv {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α ≃ β) :
    (unif α).map e = unif β := by
  classical
  ext b
  rw [PMF.map_apply, tsum_eq_single (e.symm b) fun a ha => if_neg fun h => ha (by rw [h, e.symm_apply_apply])]
  simp [PMF.uniformOfFintype_apply, Fintype.card_congr e]
theorem unif_map_invol {α : Type} [Fintype α] [Nonempty α] {f : α → α} (h : Involutive f) : (unif α).map f = unif α :=
  unif_map_equiv h.toPerm

end Graupel.Proof.Hops
