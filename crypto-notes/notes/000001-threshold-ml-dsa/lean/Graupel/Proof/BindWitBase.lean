import Graupel.Proof.BindBasis
import Graupel.Proof.BindSlot
import Graupel.Proof.RangeWitBase
import Graupel.Reshare.Witness.Element
noncomputable section
namespace Graupel.Proof.Bind
open Classical Finset Graupel.Reshare.Range
open Common (unif each each_apply)
open scoped ENNReal

theorem unif_pos {α : Type} [Fintype α] [Nonempty α] (x : α) : 0 < unif α x := by
  rw [PMF.uniformOfFintype_apply]; exact ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _)

theorem coefs_first (k : Fin 15360) : coefs first k = if k = 0 then 1 else 0 := by
  rw [first, coefs_red, Pi.single_apply]; split_ifs <;> simp
theorem first_ne : first ≠ 0 := fun h => by
  have := coefs_first 0
  rw [h, coefs_zero, if_pos rfl] at this
  exact zero_ne_one this
instance (i : Fin 6) : Nonempty (Slot i) := Fintype.card_pos_iff.1 (by rw [card_slot]; norm_num)

end Graupel.Proof.Bind
