import Ogive.Proof.Circuit.Views
/-! # A control: the values η are needed -/
noncomputable section
namespace Ogive.Wires
open Classical Finset Function Common

attribute [local irreducible] made
theorem needs : Needs := fun ρ h J c j hj => by
  have f := forms ρ h
  obtain ⟨t, ht, e⟩ := f.carry j hj
  refine ⟨⟨t, ht⟩, fun s zero => ?_⟩
  have st := settles _ (counts _ h).1 J faithful s
  simp only [st.faithful_held c, st.meets _ t ht, Circuit.term, e, st.ledBlind, st.heldBlind, (three c).2.2.2.2.1, zero, f.masks]
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_range', one_mul, ← ext_val (s (c + 2)).2]
  simp only [List.map_singleton, List.sum_singleton, show ∀ a b : Wire, a + b = .add a b from fun _ _ => rfl, Wire.piece, st.ledBit, st.heldBit, (three c).2.2.2.2.1]
  rw [show ext (0 : (circuit ρ).Strings J) t = 0 by simp [ext], add_zero, add_right_comm, twice, zero_add]
  fin_cases c <;> simp [mul_add, square, add_comm, mul_comm]
end Ogive.Wires
